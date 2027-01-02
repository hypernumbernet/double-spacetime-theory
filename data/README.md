# data/（単一情報源）

観測入力と参照値の編集はここだけ。手で Lean / TeX / Python に転記しない。

| ファイル | 内容 |
| --- | --- |
| `codata2018.toml` | CODATA 2018 入力（`G` を含む）。導出量は置かない |
| `nist/*.toml` | NIST / 文献のイオン化・電子親和力 |
| `ionization.toml` | DST 結果行と NIST id の対応（残差は生成時に計算） |
| `hylleraas.toml` | Hylleraas 変分係数の証憑 |
| `cosmology.toml` | 銀河加速度尺度 `a_gal`、`H_0`、`Ω_Λ`。`L_U` は置かない。Python が直接読み、Lean / TeX へは出さない |

## 元素カバレッジ計画

| 範囲 | 状態 | メモ |
| --- | --- | --- |
| H–F | 既存 | `nist/{h…f}.toml` + ionization 行 |
| Ne | Phase 2 で追加 | `nist/ne.toml`（`Ne_I1`–`Ne_I10`）。EA は非束縛のため行なし |
| Na–Al | 追加済み | `nist/na.toml`（`Na_I1`–`Na_I11`, `Na_EA`）、`nist/mg.toml`（`Mg_I1`–`Mg_I12`、EA なし）、`nist/al.toml`（`Al_I1`–`Al_I13`, `Al_EA`） |
| Si–P | 追加済み | `nist/si.toml`（`Si_I1`–`Si_I14`, `Si_EA`）、`nist/p.toml`（`P_I1`–`P_I15`, `P_EA`） |
| S | 追加済み | `nist/s.toml`（`S_I1`–`S_I16`, `S_EA`） |
| Cl | 追加済み | `nist/cl.toml`（`Cl_I1`–`Cl_I17`, `Cl_EA`） |
| Ar | 追加済み | `nist/ar.toml`（`Ar_I1`–`Ar_I18`、EA は非束縛のため行なし） |
| K | 追加済み | `nist/k.toml`（`K_I1`–`K_I19`, `K_EA`） |
| Ca | 追加済み | `nist/ca.toml`（`Ca_I1`–`Ca_I20`, `Ca_EA`） |
| Sc | 追加済み | `nist/sc.toml`（`Sc_I1`–`Sc_I21`, `Sc_EA`） |
| Ti | 追加済み | `nist/ti.toml`（`Ti_I1`–`Ti_I22`, `Ti_EA`） |
| V | 追加済み | `nist/v.toml`（`V_I1`–`V_I23`, `V_EA`） |
| Cr | 追加済み | `nist/cr.toml`（`Cr_I1`–`Cr_I24`, `Cr_EA`） |
| Mn | 追加済み | `nist/mn.toml`（`Mn_I1`–`Mn_I25`、EA は非束縛のため行なし） |
| Fe | 追加済み | `nist/fe.toml`（`Fe_I1`–`Fe_I26`, `Fe_EA`） |
| Co | 追加済み | `nist/co.toml`（`Co_I1`–`Co_I27`, `Co_EA`） |
| Ni | 追加済み | `nist/ni.toml`（`Ni_I1`–`Ni_I28`, `Ni_EA`） |
| Cu | 追加済み | `nist/cu.toml`（`Cu_I1`–`Cu_I29`, `Cu_EA`） |
| Zn | 追加済み | `nist/zn.toml`（`Zn_I1`–`Zn_I30`、EA は非束縛のため行なし） |
| Ga | 追加済み | `nist/ga.toml`（`Ga_I1`–`Ga_I31`, `Ga_EA`） |
| Ge | 追加済み | `nist/ge.toml`（`Ge_I1`–`Ge_I32`, `Ge_EA`） |
| As | 追加済み | `nist/as.toml`（`As_I1`–`As_I33`, `As_EA`） |
| Se | 追加済み | `nist/se.toml`（`Se_I1`–`Se_I34`, `Se_EA`） |
| Br | 追加済み | `nist/br.toml`（`Br_I1`–`Br_I35`, `Br_EA`） |
| Kr | 追加済み | `nist/kr.toml`（`Kr_I1`–`Kr_I36`、EA は非束縛のため行なし） |
| Rb | 追加済み | `nist/rb.toml`（`Rb_I1`–`Rb_I37`, `Rb_EA`） |
| Sr | 追加済み | `nist/sr.toml`（`Sr_I1`–`Sr_I38`, `Sr_EA`） |
| Y | 追加済み | `nist/y.toml`（`Y_I1`–`Y_I39`, `Y_EA`） |
| Zr | 追加済み | `nist/zr.toml`（`Zr_I1`–`Zr_I40`, `Zr_EA`） |
| Nb | 追加済み | `nist/nb.toml`（`Nb_I1`–`Nb_I41`, `Nb_EA`） |
| Mo | 追加済み | `nist/mo.toml`（`Mo_I1`–`Mo_I42`, `Mo_EA`） |
| Tc | 追加済み | `nist/tc.toml`（`Tc_I1`–`Tc_I43`, `Tc_EA`） |
| Ru | 追加済み | `nist/ru.toml`（`Ru_I1`–`Ru_I44`, `Ru_EA`） |
| Rh | 追加済み | `nist/rh.toml`（`Rh_I1`–`Rh_I45`, `Rh_EA`） |
| Pd | 追加済み | `nist/pd.toml`（`Pd_I1`–`Pd_I46`, `Pd_EA`） |
| Ag | 追加済み | `nist/ag.toml`（`Ag_I1`–`Ag_I47`, `Ag_EA`） |
| Cd | 追加済み | `nist/cd.toml`（`Cd_I1`–`Cd_I48`、EA は非束縛のため行なし） |
| In | 追加済み | `nist/in.toml`（`In_I1`–`In_I49`, `In_EA`） |
| Sn | 追加済み | `nist/sn.toml`（`Sn_I1`–`Sn_I50`, `Sn_EA`） |
| Sb | 追加済み | `nist/sb.toml`（`Sb_I1`–`Sb_I51`, `Sb_EA`） |
| Te | 追加済み | `nist/te.toml`（`Te_I1`–`Te_I52`, `Te_EA`） |
| I | 追加済み | `nist/i.toml`（`I_I1`–`I_I53`, `I_EA`） |
| Xe | 追加済み | `nist/xe.toml`（`Xe_I1`–`Xe_I54`、EA は非束縛のため行なし） |
| Cs | 追加済み | `nist/cs.toml`（`Cs_I1`–`Cs_I55`, `Cs_EA`） |
| Ba | 追加済み | `nist/ba.toml`（`Ba_I1`–`Ba_I56`, `Ba_EA`） |
| La | 追加済み | `nist/la.toml`（`La_I1`–`La_I57`, `La_EA`） |
| Ce | 追加済み | `nist/ce.toml`（`Ce_I1`–`Ce_I58`, `Ce_EA`） |
| Pr | 追加済み | `nist/pr.toml`（`Pr_I1`–`Pr_I59`, `Pr_EA`） |
| Nd | 追加済み | `nist/nd.toml`（`Nd_I1`–`Nd_I60`, `Nd_EA`） |
| Pm | 追加済み | `nist/pm.toml`（`Pm_I1`–`Pm_I61`, `Pm_EA`） |
| Sm | 追加済み | `nist/sm.toml`（`Sm_I1`–`Sm_I62`, `Sm_EA`） |
| Eu | 追加済み | `nist/eu.toml`（`Eu_I1`–`Eu_I63`, `Eu_EA`） |
| Gd | 追加済み | `nist/gd.toml`（`Gd_I1`–`Gd_I64`, `Gd_EA`） |
| Tb | 追加済み | `nist/tb.toml`（`Tb_I1`–`Tb_I65`, `Tb_EA`） |
| Dy | 追加済み | `nist/dy.toml`（`Dy_I1`–`Dy_I66`, `Dy_EA`） |
| Ho | 追加済み | `nist/ho.toml`（`Ho_I1`–`Ho_I67`, `Ho_EA`） |
| Er | 追加済み | `nist/er.toml`（`Er_I1`–`Er_I68`, `Er_EA`） |
| Tm | 追加済み | `nist/tm.toml`（`Tm_I1`–`Tm_I69`, `Tm_EA`） |
| Yb | 追加済み | `nist/yb.toml`（`Yb_I1`–`Yb_I70`、EA は非束縛のため行なし） |
| Lu | 追加済み | `nist/lu.toml`（`Lu_I1`–`Lu_I71`, `Lu_EA`） |
| Hf | 追加済み | `nist/hf.toml`（`Hf_I1`–`Hf_I72`, `Hf_EA`） |
| Ta | 追加済み | `nist/ta.toml`（`Ta_I1`–`Ta_I73`, `Ta_EA`） |
| W | 追加済み | `nist/w.toml`（`W_I1`–`W_I74`, `W_EA`） |
| Re | 追加済み | `nist/re.toml`（`Re_I1`–`Re_I75`, `Re_EA`） |
| Os | 追加済み | `nist/os.toml`（`Os_I1`–`Os_I76`, `Os_EA`） |
| Ir | 追加済み | `nist/ir.toml`（`Ir_I1`–`Ir_I77`, `Ir_EA`） |
| Pt | 追加済み | `nist/pt.toml`（`Pt_I1`–`Pt_I78`, `Pt_EA`） |
| Au | 追加済み | `nist/au.toml`（`Au_I1`–`Au_I79`, `Au_EA`） |
| Hg | 追加済み | `nist/hg.toml`（`Hg_I1`–`Hg_I80`、EA は非束縛のため行なし） |
| Tl | 追加済み | `nist/tl.toml`（`Tl_I1`–`Tl_I81`, `Tl_EA`） |
| Pb | 追加済み | `nist/pb.toml`（`Pb_I1`–`Pb_I82`, `Pb_EA`） |
| Bi | 追加済み | `nist/bi.toml`（`Bi_I1`–`Bi_I83`, `Bi_EA`） |
| Po | 追加済み | `nist/po.toml`（`Po_I1`–`Po_I84`, `Po_EA`） |
| At | 追加済み | `nist/at.toml`（`At_I1`–`At_I85`, `At_EA`） |

Python は `calc.constants` 経由でこのディレクトリを読む（方針 A）。  
Lean / TeX は `python3 scripts/emit_data.py` で再生成する。
