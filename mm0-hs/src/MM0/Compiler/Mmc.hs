-- | The MMC compiler, which compiles programs and proves that they are correct.
--
-- Only the compiler object itself has been implemented, and not the compilation of programs.
module MM0.Compiler.Mmc (missingPredef, undeclaredPredefs, unsupported) where

import Control.Applicative ((<|>))
import Data.List (find, sort)
import qualified Data.HashMap.Strict as H
import qualified Data.HashSet as HS
import Data.Maybe
import qualified Data.Text as T
import Numeric (showHex)
import MM0.Compiler.Env
import MM0.Compiler.Lisp

unsupported :: T.Text
unsupported = "compiling MMC programs is not supported by mm0-hs"

-- | Find a definition or theorem that is used by the compiler, but does not exist.
missingPredef :: Env -> Maybe T.Text
missingPredef env = message "sort" sorts (`H.member` eSorts env) <|>
    message "term" terms (isJust . getTerm env) <|> message "thm" theorems (isJust . getThm env) where
  message kind names exists = (\x -> kind <> " " <> x <> " not found") <$> find (not . exists) names

-- | The elements of a map that are not used by the compiler.
undeclaredPredefs :: AtomMap -> [Atom]
undeclaredPredefs m = sort (filter (not . (`HS.member` predefs)) (H.keys m)) where
  predefs = HS.fromList (sorts ++ terms ++ theorems)

sorts :: [Atom]
sorts = T.words "set string"

terms :: [Atom]
terms = concat [
  numbered "d" show [0 .. 16],
  numbered "x" hex digits,
  numbered "_x00x" hex digits,
  map ("REX_" <>) rexNames,
  map ("splitBits" <>) splits,
  T.words "\
  \fal tru eq ne d0 suc add mul le lt znsub pr cons sadd scons s0 s1 h2n hex ch c2n s2n bit wSz8 \
  \wSz32 wSz64 wsizeBytes opSize opSizeW base_RIP base_reg unopInc unopDec unopNot unopNeg strlen \
  \assemble assembleA ASM0 ASM_A localAssemble localAssemble0 asmAt asmEntry asmProc assembled \
  \parseInst IRM_reg IRM_mem IRM_imm32 IRM_imm64 isU64 parseUBytes parseIBytesPos parseIBytesNeg \
  \posZ negZ parseImmN parseImm8 parseImm32 parseImm64 parseImm8S parseImm32S parseImm consStr \
  \parseDisplacement scaleReg parseSI sibSideCond modrmSideCond parseModRM2 parseModRM parseBinop \
  \hasREX instBinop instShift instImm instMovSX instMovZX instMov instPush instPop instJump \
  \instJCC instCall instRet instCDX instLea instTest instUnop instMul instDiv instSetCC instCMov \
  \instSysCall instUD2 instAssert parseOpc mkGCtx getContent resultUnit getResult eVar eInt E0 \
  \eSn eAppend e_const e_len pe0 peListP peList pe_layout tyUnit tyFalse tyU8 tyU16 tyU32 tyU64 \
  \tyNat tyI8 tyI16 tyI32 tyI64 tyInt tyTyped tyArray tyNot ty_sizeof tyMoved tyResult noRet \
  \epiRet epiFree epiPop mkPCtx1 mkPCtx mkBCtx mkTCtx vctx0 vctxA vVar vHyp okVCtxPush okVCtxGet \
  \okVCtxTake meTyped mePart me_sizeof me_ty_sizeof e_reassoc incMExpr pushMExpr mctx0 FREE \
  \stkFREE REG mVal mSpill mctxA bddMCtx okMCtx pushMCtx getMCtxR getMCtxS replaceMCtxR \
  \replaceMCtxS ok0 labelA label1 findLabel labelGroup0 labelGroup findLabels okLabelGroups \
  \okCode okPrologue okAssembled aVar aHyp arg0 argS accumArgs mkArgs clob0 clobS accumClob \
  \okProc buildStart okStart okPushVariant variantValue addLabels okLabels okBlock checkRet \
  \okEpilogue getEpi okConst withFlags invertCond flagCond subst0 substS substTy buildSubst \
  \applyCall applyCallG ELF_lit okProg \
  \"]

theorems :: [Atom]
theorems = concat [
  concat [numbered x hex digits | x <- ["h2n", "decsuc", "strlen", "isU64_", "parseSI_"]],
  ["declt" <> hexT a <> hexT b | a <- [0 .. 14], b <- digits, a < b],
  [x <> hexT a <> hexT b | x <- ["decadd", "decadc"], a <- digits, b <- digits],
  ["xbit" <> hexT n <> showT i | n <- digits, i <- [0 .. 3 :: Int]],
  ["REX_" <> x <> suffix | suffix <- ["_0", "_Si"], x <- rexNames],
  numbered "strlen_x00x" hex [1 .. 15],
  numbered "parseUBytes_x00x" hex [1 .. 7],
  ["splitBits" <> x <> "_" <> hexT n | x <- splits, n <- digits],
  numbered "sibSideCond_M" show [1, 2],
  numbered "sibSideCond_B" show (filter (/= 5) [0 .. 7]),
  numbered "modrmSideCond_5" show [1, 2],
  numbered "modrmSideCond_" show (filter (`notElem` [4, 5]) [0 .. 7]),
  T.words "\
  \ltlei ltnei ltneri leid decsucxf decsucx decltx1 decltx2 declt0x add_xx0 add_xx1 add_0x0 \
  \add_0x1 add_x00 add_x01 adc_xx0 adc_xx1 adc_0x0 adc_0x1 adc_x00 adc_x01 wSz8Bytesx wSz32Bytesx \
  \wSz64Bytesx opSize_64 opSize_32 opSize_8 opSizeW_0 opSizeW_S assembleA_I localAssembleA_I \
  \localAssemble0_0 localAssemble0_l localAssemble0_r localAssemble0_A asmAtI asmAt0 asmEntryI \
  \asmEntry0 asmProcI assemble_pad assembledI assembled_l assembled_r parseInstE parseInst01 \
  \parseInst11 parseInst00 parseInst10 parseUBytesS parseUBytesS1 parseUBytesS2 parseUBytes01 \
  \parseUBytes02 parseIBytesPosS parseIBytesPosS2 parseIBytesPosS1 parseIBytesPos02 \
  \parseIBytesPos01 parseIBytesNegS parseIBytesNegS2 parseIBytesNegS1 parseIBytesNegS0 \
  \parseIBytesNeg02 parseIBytesNeg01 znsub_posZ znsub_negZ parseImmN_pos parseImmN_neg \
  \parseImm8_I parseImm32_I parseImm64_I parseImm8S_0 parseImm8S_I parseImm32S_0 parseImm32S_I \
  \parseImm_8 parseImm_32 parseImm_64 consStr0 consStrS parseDisplacement_0 parseDisplacement_8 \
  \parseDisplacement_32 parseModRM2_reg parseModRM2_rip parseModRM2_sib0 parseModRM2_sibReg \
  \parseModRM2_disp parseModRM_I parseBinopBinop parseBinopClear32 parseBinopClear64 hasREX0 \
  \hasREXS parseFallthrough parseBinopRAX parseBinopImm parseBinopImm8 parseBinopReg parseBinopHi \
  \parseBinopHi1 parseBinopHiReg parseMovSLQ parseMovSB parseMovZB parseMovStore parseMovLoad \
  \parseMovZLQ parseMov32 parseMov64 parseMovImm parsePushImm8 parsePushImm32 parsePushReg \
  \parsePushMem parsePopReg parseJump8 parseJump32 parseJCC8 parseJCCTwo parseCall parseRet \
  \parseCDQ parseCQO parseLea32 parseLea64 parseTest parseTestRAX parseTestHi parseInc parseDec \
  \parseNot parseNeg parseMul parseDiv parseSetCC parseCMov parseSysCall parseUD2 parseAssert \
  \getContentGI getResultGI eInt_const e_len_reassoc tyMoved_emp tyMoved_false tyMoved_u8 \
  \tyMoved_u16 tyMoved_u32 tyMoved_u64 tyMoved_i8 tyMoved_i16 tyMoved_i32 tyMoved_i64 \
  \tyMoved_typed tyMoved_array tyResult_unit okVCtxPush_1 okVCtxPush_S okVCtxPush_R \
  \okVCtxPush_get okVCtxGet_R okVCtxGet_l okVCtxGet_r okVCtxTake_move_var okVCtxTake_ref_var \
  \okVCtxTake_move_hyp okVCtxTake_ref_hyp okVCtxTake_l okVCtxTake_r meTyped_ty_sizeof \
  \mePart_ty_sizeof e_reassoc_id e_reassoc_assoc incMExpr_id incMExpr_tr incMExpr_nil \
  \incMExpr_list incMExpr_listS incMExpr_listC pushMExpr_full pushMExpr_trL pushMExpr_trR \
  \pushMExpr_list pushMExpr_listS bddMCtx_FREE bddMCtx_REG bddMCtx_A okMCtx_0 okMCtx_S pushMCtx_0 \
  \pushMCtx_1L pushMCtx_1R pushMCtx_L pushMCtx_R pushMCtx_rotL pushMCtx_rotR getMCtxR_reg \
  \getMCtxR_L getMCtxR_R getMCtxS_val getMCtxS_spill getMCtxS_L getMCtxS_R replaceMCtxR_free \
  \replaceMCtxR_reg replaceMCtxR_L replaceMCtxR_R replaceMCtxR_rotL replaceMCtxR_rotR \
  \replaceMCtxS_split replaceMCtxS_startP replaceMCtxS_push replaceMCtxS_spill \
  \replaceMCtxS_respill replaceMCtxS_L replaceMCtxS_R replaceMCtxS_rotL replaceMCtxS_rotR \
  \findLabel_l findLabel_r findLabel_1 findLabels_1 findLabels_S okLabelGroupsI okCode_0 \
  \okCode_id okCode_A okCode_0A okCode_tr okCode_trL okPrologue_push okPrologue_alloc0 \
  \okPrologue_alloc okAssembledI okAssembled_l okAssembled_r accumArgs0 accumArgsVar accumArgsHyp \
  \accumClob_0 accumClob_S okProcI buildStartI okStartI addLabels_A addLabels_1 addLabels_0 \
  \okLabels_l okLabels_r okLabels_I okLabels_1 okBlock_weak okBlock_I okBlock_0 okBlock_label \
  \checkRetI okEpilogue_ret okEpilogue_pop okEpilogue_free okEpilogue_E getEpiI okConst_i8_pos \
  \okConst_i8_neg okConst_i32 okConst_i64_32 okConst_i64 okConst_u8 okConst_u32_pos \
  \okConst_u64_32_pos okConst_u64_pos okConst_u32_neg okConst_u64_neg buildSubst_0 buildSubst_var \
  \buildSubst_hyp applyCall_I applyCallG_I ok_movRR ok_load ok_load64 ok_store ok_store64 ok_jump \
  \ok_loadImm ok_ud2 ok_call_func ok_call_func_0 ok_call_proc ok_fail ok_exit okProgI sorry \
  \"]

rexNames, splits :: [T.Text]
rexNames = ["B", "X", "R", "W"]
splits = ["13", "22", "31", "121", "1111"]

digits :: [Int]
digits = [0 .. 15]

hex :: Int -> String
hex n = showHex n ""

hexT :: Int -> T.Text
hexT = T.pack . hex

-- | Names that end with a number.
numbered :: T.Text -> (Int -> String) -> [Int] -> [Atom]
numbered x f = map ((x <>) . T.pack . f)
