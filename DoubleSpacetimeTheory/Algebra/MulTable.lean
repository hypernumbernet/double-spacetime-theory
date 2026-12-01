import DoubleSpacetimeTheory.Algebra.DualMap

/-!
# Multiplication table

Both appendix tables, read as products of the same sixteen-dimensional basis.
-/

set_option linter.unusedSimpArgs false

open TensorProduct Algebra.TensorProduct

namespace DoubleSpacetimeTheory

def named : Fin 15 → Bi
  | 0 => e0
  | 1 => e1
  | 2 => e2
  | 3 => e3
  | 4 => biI
  | 5 => biJ
  | 6 => biK
  | 7 => bI
  | 8 => bJ
  | 9 => bK
  | 10 => dual0
  | 11 => dual1
  | 12 => dual2
  | 13 => dual3
  | 14 => pseudoscalar

macro "basis_mul" : tactic =>
  `(tactic| simp [e0, e1, e2, e3, biI, biJ, biK, bI, bJ, bK, dual0, dual1, dual2, dual3,
      pseudoscalar, pure, tmul_mul_tmul, qI_sq, qJ_sq, qK_sq, qI_mul_qJ, qJ_mul_qK, qK_mul_qI,
      qJ_mul_qI, qK_mul_qJ, qI_mul_qK, qJ_mul_qOne, qK_mul_qOne, qOne_mul_qI, qOne_mul_qJ,
      qOne_mul_qK, qOne_eq_one, neg_tmul, tmul_neg, neg_neg, one_def, neg_one_tmul_one,
      one_tmul_neg_one, neg_one_tmul_neg_one])

lemma mul_0_0 : e0 * e0 = (-1 : Bi) := by basis_mul
lemma mul_0_1 : e0 * e1 = biI := by basis_mul
lemma mul_0_2 : e0 * e2 = biJ := by basis_mul
lemma mul_0_3 : e0 * e3 = biK := by basis_mul
lemma mul_0_4 : e0 * biI = (-e1) := by basis_mul
lemma mul_0_5 : e0 * biJ = (-e2) := by basis_mul
lemma mul_0_6 : e0 * biK = (-e3) := by basis_mul
lemma mul_0_7 : e0 * bI = dual1 := by basis_mul
lemma mul_0_8 : e0 * bJ = dual2 := by basis_mul
lemma mul_0_9 : e0 * bK = dual3 := by basis_mul
lemma mul_0_10 : e0 * dual0 = pseudoscalar := by basis_mul
lemma mul_0_11 : e0 * dual1 = (-bI) := by basis_mul
lemma mul_0_12 : e0 * dual2 = (-bJ) := by basis_mul
lemma mul_0_13 : e0 * dual3 = (-bK) := by basis_mul
lemma mul_0_14 : e0 * pseudoscalar = (-dual0) := by basis_mul
lemma mul_1_0 : e1 * e0 = (-biI) := by basis_mul
lemma mul_1_1 : e1 * e1 = (1 : Bi) := by basis_mul
lemma mul_1_2 : e1 * e2 = (-bK) := by basis_mul
lemma mul_1_3 : e1 * e3 = bJ := by basis_mul
lemma mul_1_4 : e1 * biI = (-e0) := by basis_mul
lemma mul_1_5 : e1 * biJ = dual3 := by basis_mul
lemma mul_1_6 : e1 * biK = (-dual2) := by basis_mul
lemma mul_1_7 : e1 * bI = (-dual0) := by basis_mul
lemma mul_1_8 : e1 * bJ = e3 := by basis_mul
lemma mul_1_9 : e1 * bK = (-e2) := by basis_mul
lemma mul_1_10 : e1 * dual0 = (-bI) := by basis_mul
lemma mul_1_11 : e1 * dual1 = pseudoscalar := by basis_mul
lemma mul_1_12 : e1 * dual2 = (-biK) := by basis_mul
lemma mul_1_13 : e1 * dual3 = biJ := by basis_mul
lemma mul_1_14 : e1 * pseudoscalar = dual1 := by basis_mul
lemma mul_2_0 : e2 * e0 = (-biJ) := by basis_mul
lemma mul_2_1 : e2 * e1 = bK := by basis_mul
lemma mul_2_2 : e2 * e2 = (1 : Bi) := by basis_mul
lemma mul_2_3 : e2 * e3 = (-bI) := by basis_mul
lemma mul_2_4 : e2 * biI = (-dual3) := by basis_mul
lemma mul_2_5 : e2 * biJ = (-e0) := by basis_mul
lemma mul_2_6 : e2 * biK = dual1 := by basis_mul
lemma mul_2_7 : e2 * bI = (-e3) := by basis_mul
lemma mul_2_8 : e2 * bJ = (-dual0) := by basis_mul
lemma mul_2_9 : e2 * bK = e1 := by basis_mul
lemma mul_2_10 : e2 * dual0 = (-bJ) := by basis_mul
lemma mul_2_11 : e2 * dual1 = biK := by basis_mul
lemma mul_2_12 : e2 * dual2 = pseudoscalar := by basis_mul
lemma mul_2_13 : e2 * dual3 = (-biI) := by basis_mul
lemma mul_2_14 : e2 * pseudoscalar = dual2 := by basis_mul
lemma mul_3_0 : e3 * e0 = (-biK) := by basis_mul
lemma mul_3_1 : e3 * e1 = (-bJ) := by basis_mul
lemma mul_3_2 : e3 * e2 = bI := by basis_mul
lemma mul_3_3 : e3 * e3 = (1 : Bi) := by basis_mul
lemma mul_3_4 : e3 * biI = dual2 := by basis_mul
lemma mul_3_5 : e3 * biJ = (-dual1) := by basis_mul
lemma mul_3_6 : e3 * biK = (-e0) := by basis_mul
lemma mul_3_7 : e3 * bI = e2 := by basis_mul
lemma mul_3_8 : e3 * bJ = (-e1) := by basis_mul
lemma mul_3_9 : e3 * bK = (-dual0) := by basis_mul
lemma mul_3_10 : e3 * dual0 = (-bK) := by basis_mul
lemma mul_3_11 : e3 * dual1 = (-biJ) := by basis_mul
lemma mul_3_12 : e3 * dual2 = biI := by basis_mul
lemma mul_3_13 : e3 * dual3 = pseudoscalar := by basis_mul
lemma mul_3_14 : e3 * pseudoscalar = dual3 := by basis_mul
lemma mul_4_0 : biI * e0 = e1 := by basis_mul
lemma mul_4_1 : biI * e1 = e0 := by basis_mul
lemma mul_4_2 : biI * e2 = (-dual3) := by basis_mul
lemma mul_4_3 : biI * e3 = dual2 := by basis_mul
lemma mul_4_4 : biI * biI = (1 : Bi) := by basis_mul
lemma mul_4_5 : biI * biJ = (-bK) := by basis_mul
lemma mul_4_6 : biI * biK = bJ := by basis_mul
lemma mul_4_7 : biI * bI = (-pseudoscalar) := by basis_mul
lemma mul_4_8 : biI * bJ = biK := by basis_mul
lemma mul_4_9 : biI * bK = (-biJ) := by basis_mul
lemma mul_4_10 : biI * dual0 = (-dual1) := by basis_mul
lemma mul_4_11 : biI * dual1 = (-dual0) := by basis_mul
lemma mul_4_12 : biI * dual2 = e3 := by basis_mul
lemma mul_4_13 : biI * dual3 = (-e2) := by basis_mul
lemma mul_4_14 : biI * pseudoscalar = (-bI) := by basis_mul
lemma mul_5_0 : biJ * e0 = e2 := by basis_mul
lemma mul_5_1 : biJ * e1 = dual3 := by basis_mul
lemma mul_5_2 : biJ * e2 = e0 := by basis_mul
lemma mul_5_3 : biJ * e3 = (-dual1) := by basis_mul
lemma mul_5_4 : biJ * biI = bK := by basis_mul
lemma mul_5_5 : biJ * biJ = (1 : Bi) := by basis_mul
lemma mul_5_6 : biJ * biK = (-bI) := by basis_mul
lemma mul_5_7 : biJ * bI = (-biK) := by basis_mul
lemma mul_5_8 : biJ * bJ = (-pseudoscalar) := by basis_mul
lemma mul_5_9 : biJ * bK = biI := by basis_mul
lemma mul_5_10 : biJ * dual0 = (-dual2) := by basis_mul
lemma mul_5_11 : biJ * dual1 = (-e3) := by basis_mul
lemma mul_5_12 : biJ * dual2 = (-dual0) := by basis_mul
lemma mul_5_13 : biJ * dual3 = e1 := by basis_mul
lemma mul_5_14 : biJ * pseudoscalar = (-bJ) := by basis_mul
lemma mul_6_0 : biK * e0 = e3 := by basis_mul
lemma mul_6_1 : biK * e1 = (-dual2) := by basis_mul
lemma mul_6_2 : biK * e2 = dual1 := by basis_mul
lemma mul_6_3 : biK * e3 = e0 := by basis_mul
lemma mul_6_4 : biK * biI = (-bJ) := by basis_mul
lemma mul_6_5 : biK * biJ = bI := by basis_mul
lemma mul_6_6 : biK * biK = (1 : Bi) := by basis_mul
lemma mul_6_7 : biK * bI = biJ := by basis_mul
lemma mul_6_8 : biK * bJ = (-biI) := by basis_mul
lemma mul_6_9 : biK * bK = (-pseudoscalar) := by basis_mul
lemma mul_6_10 : biK * dual0 = (-dual3) := by basis_mul
lemma mul_6_11 : biK * dual1 = e2 := by basis_mul
lemma mul_6_12 : biK * dual2 = (-e1) := by basis_mul
lemma mul_6_13 : biK * dual3 = (-dual0) := by basis_mul
lemma mul_6_14 : biK * pseudoscalar = (-bK) := by basis_mul
lemma mul_7_0 : bI * e0 = dual1 := by basis_mul
lemma mul_7_1 : bI * e1 = (-dual0) := by basis_mul
lemma mul_7_2 : bI * e2 = e3 := by basis_mul
lemma mul_7_3 : bI * e3 = (-e2) := by basis_mul
lemma mul_7_4 : bI * biI = (-pseudoscalar) := by basis_mul
lemma mul_7_5 : bI * biJ = biK := by basis_mul
lemma mul_7_6 : bI * biK = (-biJ) := by basis_mul
lemma mul_7_7 : bI * bI = (-1 : Bi) := by basis_mul
lemma mul_7_8 : bI * bJ = bK := by basis_mul
lemma mul_7_9 : bI * bK = (-bJ) := by basis_mul
lemma mul_7_10 : bI * dual0 = e1 := by basis_mul
lemma mul_7_11 : bI * dual1 = (-e0) := by basis_mul
lemma mul_7_12 : bI * dual2 = dual3 := by basis_mul
lemma mul_7_13 : bI * dual3 = (-dual2) := by basis_mul
lemma mul_7_14 : bI * pseudoscalar = biI := by basis_mul
lemma mul_8_0 : bJ * e0 = dual2 := by basis_mul
lemma mul_8_1 : bJ * e1 = (-e3) := by basis_mul
lemma mul_8_2 : bJ * e2 = (-dual0) := by basis_mul
lemma mul_8_3 : bJ * e3 = e1 := by basis_mul
lemma mul_8_4 : bJ * biI = (-biK) := by basis_mul
lemma mul_8_5 : bJ * biJ = (-pseudoscalar) := by basis_mul
lemma mul_8_6 : bJ * biK = biI := by basis_mul
lemma mul_8_7 : bJ * bI = (-bK) := by basis_mul
lemma mul_8_8 : bJ * bJ = (-1 : Bi) := by basis_mul
lemma mul_8_9 : bJ * bK = bI := by basis_mul
lemma mul_8_10 : bJ * dual0 = e2 := by basis_mul
lemma mul_8_11 : bJ * dual1 = (-dual3) := by basis_mul
lemma mul_8_12 : bJ * dual2 = (-e0) := by basis_mul
lemma mul_8_13 : bJ * dual3 = dual1 := by basis_mul
lemma mul_8_14 : bJ * pseudoscalar = biJ := by basis_mul
lemma mul_9_0 : bK * e0 = dual3 := by basis_mul
lemma mul_9_1 : bK * e1 = e2 := by basis_mul
lemma mul_9_2 : bK * e2 = (-e1) := by basis_mul
lemma mul_9_3 : bK * e3 = (-dual0) := by basis_mul
lemma mul_9_4 : bK * biI = biJ := by basis_mul
lemma mul_9_5 : bK * biJ = (-biI) := by basis_mul
lemma mul_9_6 : bK * biK = (-pseudoscalar) := by basis_mul
lemma mul_9_7 : bK * bI = bJ := by basis_mul
lemma mul_9_8 : bK * bJ = (-bI) := by basis_mul
lemma mul_9_9 : bK * bK = (-1 : Bi) := by basis_mul
lemma mul_9_10 : bK * dual0 = e3 := by basis_mul
lemma mul_9_11 : bK * dual1 = dual2 := by basis_mul
lemma mul_9_12 : bK * dual2 = (-dual1) := by basis_mul
lemma mul_9_13 : bK * dual3 = (-e0) := by basis_mul
lemma mul_9_14 : bK * pseudoscalar = biK := by basis_mul
lemma mul_10_0 : dual0 * e0 = (-pseudoscalar) := by basis_mul
lemma mul_10_1 : dual0 * e1 = (-bI) := by basis_mul
lemma mul_10_2 : dual0 * e2 = (-bJ) := by basis_mul
lemma mul_10_3 : dual0 * e3 = (-bK) := by basis_mul
lemma mul_10_4 : dual0 * biI = dual1 := by basis_mul
lemma mul_10_5 : dual0 * biJ = dual2 := by basis_mul
lemma mul_10_6 : dual0 * biK = dual3 := by basis_mul
lemma mul_10_7 : dual0 * bI = e1 := by basis_mul
lemma mul_10_8 : dual0 * bJ = e2 := by basis_mul
lemma mul_10_9 : dual0 * bK = e3 := by basis_mul
lemma mul_10_10 : dual0 * dual0 = (-1 : Bi) := by basis_mul
lemma mul_10_11 : dual0 * dual1 = (-biI) := by basis_mul
lemma mul_10_12 : dual0 * dual2 = (-biJ) := by basis_mul
lemma mul_10_13 : dual0 * dual3 = (-biK) := by basis_mul
lemma mul_10_14 : dual0 * pseudoscalar = e0 := by basis_mul
lemma mul_11_0 : dual1 * e0 = (-bI) := by basis_mul
lemma mul_11_1 : dual1 * e1 = (-pseudoscalar) := by basis_mul
lemma mul_11_2 : dual1 * e2 = biK := by basis_mul
lemma mul_11_3 : dual1 * e3 = (-biJ) := by basis_mul
lemma mul_11_4 : dual1 * biI = dual0 := by basis_mul
lemma mul_11_5 : dual1 * biJ = (-e3) := by basis_mul
lemma mul_11_6 : dual1 * biK = e2 := by basis_mul
lemma mul_11_7 : dual1 * bI = (-e0) := by basis_mul
lemma mul_11_8 : dual1 * bJ = dual3 := by basis_mul
lemma mul_11_9 : dual1 * bK = (-dual2) := by basis_mul
lemma mul_11_10 : dual1 * dual0 = biI := by basis_mul
lemma mul_11_11 : dual1 * dual1 = (1 : Bi) := by basis_mul
lemma mul_11_12 : dual1 * dual2 = (-bK) := by basis_mul
lemma mul_11_13 : dual1 * dual3 = bJ := by basis_mul
lemma mul_11_14 : dual1 * pseudoscalar = (-e1) := by basis_mul
lemma mul_12_0 : dual2 * e0 = (-bJ) := by basis_mul
lemma mul_12_1 : dual2 * e1 = (-biK) := by basis_mul
lemma mul_12_2 : dual2 * e2 = (-pseudoscalar) := by basis_mul
lemma mul_12_3 : dual2 * e3 = biI := by basis_mul
lemma mul_12_4 : dual2 * biI = e3 := by basis_mul
lemma mul_12_5 : dual2 * biJ = dual0 := by basis_mul
lemma mul_12_6 : dual2 * biK = (-e1) := by basis_mul
lemma mul_12_7 : dual2 * bI = (-dual3) := by basis_mul
lemma mul_12_8 : dual2 * bJ = (-e0) := by basis_mul
lemma mul_12_9 : dual2 * bK = dual1 := by basis_mul
lemma mul_12_10 : dual2 * dual0 = biJ := by basis_mul
lemma mul_12_11 : dual2 * dual1 = bK := by basis_mul
lemma mul_12_12 : dual2 * dual2 = (1 : Bi) := by basis_mul
lemma mul_12_13 : dual2 * dual3 = (-bI) := by basis_mul
lemma mul_12_14 : dual2 * pseudoscalar = (-e2) := by basis_mul
lemma mul_13_0 : dual3 * e0 = (-bK) := by basis_mul
lemma mul_13_1 : dual3 * e1 = biJ := by basis_mul
lemma mul_13_2 : dual3 * e2 = (-biI) := by basis_mul
lemma mul_13_3 : dual3 * e3 = (-pseudoscalar) := by basis_mul
lemma mul_13_4 : dual3 * biI = (-e2) := by basis_mul
lemma mul_13_5 : dual3 * biJ = e1 := by basis_mul
lemma mul_13_6 : dual3 * biK = dual0 := by basis_mul
lemma mul_13_7 : dual3 * bI = dual2 := by basis_mul
lemma mul_13_8 : dual3 * bJ = (-dual1) := by basis_mul
lemma mul_13_9 : dual3 * bK = (-e0) := by basis_mul
lemma mul_13_10 : dual3 * dual0 = biK := by basis_mul
lemma mul_13_11 : dual3 * dual1 = (-bJ) := by basis_mul
lemma mul_13_12 : dual3 * dual2 = bI := by basis_mul
lemma mul_13_13 : dual3 * dual3 = (1 : Bi) := by basis_mul
lemma mul_13_14 : dual3 * pseudoscalar = (-e3) := by basis_mul
lemma mul_14_0 : pseudoscalar * e0 = dual0 := by basis_mul
lemma mul_14_1 : pseudoscalar * e1 = (-dual1) := by basis_mul
lemma mul_14_2 : pseudoscalar * e2 = (-dual2) := by basis_mul
lemma mul_14_3 : pseudoscalar * e3 = (-dual3) := by basis_mul
lemma mul_14_4 : pseudoscalar * biI = (-bI) := by basis_mul
lemma mul_14_5 : pseudoscalar * biJ = (-bJ) := by basis_mul
lemma mul_14_6 : pseudoscalar * biK = (-bK) := by basis_mul
lemma mul_14_7 : pseudoscalar * bI = biI := by basis_mul
lemma mul_14_8 : pseudoscalar * bJ = biJ := by basis_mul
lemma mul_14_9 : pseudoscalar * bK = biK := by basis_mul
lemma mul_14_10 : pseudoscalar * dual0 = (-e0) := by basis_mul
lemma mul_14_11 : pseudoscalar * dual1 = e1 := by basis_mul
lemma mul_14_12 : pseudoscalar * dual2 = e2 := by basis_mul
lemma mul_14_13 : pseudoscalar * dual3 = e3 := by basis_mul
lemma mul_14_14 : pseudoscalar * pseudoscalar = (-1 : Bi) := by basis_mul

lemma ident_01 : e0 * e1 = biI := by basis_mul
lemma ident_02 : e0 * e2 = biJ := by basis_mul
lemma ident_03 : e0 * e3 = biK := by basis_mul
lemma ident_32 : e3 * e2 = bI := by basis_mul
lemma ident_13 : e1 * e3 = bJ := by basis_mul
lemma ident_21 : e2 * e1 = bK := by basis_mul
lemma ident_123 : e1 * e2 * e3 = dual0 := by basis_mul
lemma ident_032 : e0 * e3 * e2 = dual1 := by basis_mul
lemma ident_013 : e0 * e1 * e3 = dual2 := by basis_mul
lemma ident_021 : e0 * e2 * e1 = dual3 := by basis_mul
lemma ident_0123 : e0 * e1 * e2 * e3 = pseudoscalar := by basis_mul
lemma cl_0_0 : (e0) * (e0) = (-1 : Bi) := by
  rw [mul_0_0]
lemma cl_0_1 : (e0) * (e1) = biI := by
  rw [mul_0_1]
lemma cl_0_2 : (e0) * (e2) = biJ := by
  rw [mul_0_2]
lemma cl_0_3 : (e0) * (e3) = biK := by
  rw [mul_0_3]
lemma cl_0_01 : (e0) * (e0 * e1) = (-e1) := by
  conv_lhs => arg 2; rw [ident_01]
  rw [mul_0_4]
lemma cl_0_02 : (e0) * (e0 * e2) = (-e2) := by
  conv_lhs => arg 2; rw [ident_02]
  rw [mul_0_5]
lemma cl_0_03 : (e0) * (e0 * e3) = (-e3) := by
  conv_lhs => arg 2; rw [ident_03]
  rw [mul_0_6]
lemma cl_0_32 : (e0) * (e3 * e2) = dual1 := by
  conv_lhs => arg 2; rw [ident_32]
  rw [mul_0_7]
lemma cl_0_13 : (e0) * (e1 * e3) = dual2 := by
  conv_lhs => arg 2; rw [ident_13]
  rw [mul_0_8]
lemma cl_0_21 : (e0) * (e2 * e1) = dual3 := by
  conv_lhs => arg 2; rw [ident_21]
  rw [mul_0_9]
lemma cl_0_123 : (e0) * (e1 * e2 * e3) = pseudoscalar := by
  conv_lhs => arg 2; rw [ident_123]
  rw [mul_0_10]
lemma cl_0_032 : (e0) * (e0 * e3 * e2) = (-bI) := by
  conv_lhs => arg 2; rw [ident_032]
  rw [mul_0_11]
lemma cl_0_013 : (e0) * (e0 * e1 * e3) = (-bJ) := by
  conv_lhs => arg 2; rw [ident_013]
  rw [mul_0_12]
lemma cl_0_021 : (e0) * (e0 * e2 * e1) = (-bK) := by
  conv_lhs => arg 2; rw [ident_021]
  rw [mul_0_13]
lemma cl_0_0123 : (e0) * (e0 * e1 * e2 * e3) = (-dual0) := by
  conv_lhs => arg 2; rw [ident_0123]
  rw [mul_0_14]
lemma cl_1_0 : (e1) * (e0) = (-biI) := by
  rw [mul_1_0]
lemma cl_1_1 : (e1) * (e1) = (1 : Bi) := by
  rw [mul_1_1]
lemma cl_1_2 : (e1) * (e2) = (-bK) := by
  rw [mul_1_2]
lemma cl_1_3 : (e1) * (e3) = bJ := by
  rw [mul_1_3]
lemma cl_1_01 : (e1) * (e0 * e1) = (-e0) := by
  conv_lhs => arg 2; rw [ident_01]
  rw [mul_1_4]
lemma cl_1_02 : (e1) * (e0 * e2) = dual3 := by
  conv_lhs => arg 2; rw [ident_02]
  rw [mul_1_5]
lemma cl_1_03 : (e1) * (e0 * e3) = (-dual2) := by
  conv_lhs => arg 2; rw [ident_03]
  rw [mul_1_6]
lemma cl_1_32 : (e1) * (e3 * e2) = (-dual0) := by
  conv_lhs => arg 2; rw [ident_32]
  rw [mul_1_7]
lemma cl_1_13 : (e1) * (e1 * e3) = e3 := by
  conv_lhs => arg 2; rw [ident_13]
  rw [mul_1_8]
lemma cl_1_21 : (e1) * (e2 * e1) = (-e2) := by
  conv_lhs => arg 2; rw [ident_21]
  rw [mul_1_9]
lemma cl_1_123 : (e1) * (e1 * e2 * e3) = (-bI) := by
  conv_lhs => arg 2; rw [ident_123]
  rw [mul_1_10]
lemma cl_1_032 : (e1) * (e0 * e3 * e2) = pseudoscalar := by
  conv_lhs => arg 2; rw [ident_032]
  rw [mul_1_11]
lemma cl_1_013 : (e1) * (e0 * e1 * e3) = (-biK) := by
  conv_lhs => arg 2; rw [ident_013]
  rw [mul_1_12]
lemma cl_1_021 : (e1) * (e0 * e2 * e1) = biJ := by
  conv_lhs => arg 2; rw [ident_021]
  rw [mul_1_13]
lemma cl_1_0123 : (e1) * (e0 * e1 * e2 * e3) = dual1 := by
  conv_lhs => arg 2; rw [ident_0123]
  rw [mul_1_14]
lemma cl_2_0 : (e2) * (e0) = (-biJ) := by
  rw [mul_2_0]
lemma cl_2_1 : (e2) * (e1) = bK := by
  rw [mul_2_1]
lemma cl_2_2 : (e2) * (e2) = (1 : Bi) := by
  rw [mul_2_2]
lemma cl_2_3 : (e2) * (e3) = (-bI) := by
  rw [mul_2_3]
lemma cl_2_01 : (e2) * (e0 * e1) = (-dual3) := by
  conv_lhs => arg 2; rw [ident_01]
  rw [mul_2_4]
lemma cl_2_02 : (e2) * (e0 * e2) = (-e0) := by
  conv_lhs => arg 2; rw [ident_02]
  rw [mul_2_5]
lemma cl_2_03 : (e2) * (e0 * e3) = dual1 := by
  conv_lhs => arg 2; rw [ident_03]
  rw [mul_2_6]
lemma cl_2_32 : (e2) * (e3 * e2) = (-e3) := by
  conv_lhs => arg 2; rw [ident_32]
  rw [mul_2_7]
lemma cl_2_13 : (e2) * (e1 * e3) = (-dual0) := by
  conv_lhs => arg 2; rw [ident_13]
  rw [mul_2_8]
lemma cl_2_21 : (e2) * (e2 * e1) = e1 := by
  conv_lhs => arg 2; rw [ident_21]
  rw [mul_2_9]
lemma cl_2_123 : (e2) * (e1 * e2 * e3) = (-bJ) := by
  conv_lhs => arg 2; rw [ident_123]
  rw [mul_2_10]
lemma cl_2_032 : (e2) * (e0 * e3 * e2) = biK := by
  conv_lhs => arg 2; rw [ident_032]
  rw [mul_2_11]
lemma cl_2_013 : (e2) * (e0 * e1 * e3) = pseudoscalar := by
  conv_lhs => arg 2; rw [ident_013]
  rw [mul_2_12]
lemma cl_2_021 : (e2) * (e0 * e2 * e1) = (-biI) := by
  conv_lhs => arg 2; rw [ident_021]
  rw [mul_2_13]
lemma cl_2_0123 : (e2) * (e0 * e1 * e2 * e3) = dual2 := by
  conv_lhs => arg 2; rw [ident_0123]
  rw [mul_2_14]
lemma cl_3_0 : (e3) * (e0) = (-biK) := by
  rw [mul_3_0]
lemma cl_3_1 : (e3) * (e1) = (-bJ) := by
  rw [mul_3_1]
lemma cl_3_2 : (e3) * (e2) = bI := by
  rw [mul_3_2]
lemma cl_3_3 : (e3) * (e3) = (1 : Bi) := by
  rw [mul_3_3]
lemma cl_3_01 : (e3) * (e0 * e1) = dual2 := by
  conv_lhs => arg 2; rw [ident_01]
  rw [mul_3_4]
lemma cl_3_02 : (e3) * (e0 * e2) = (-dual1) := by
  conv_lhs => arg 2; rw [ident_02]
  rw [mul_3_5]
lemma cl_3_03 : (e3) * (e0 * e3) = (-e0) := by
  conv_lhs => arg 2; rw [ident_03]
  rw [mul_3_6]
lemma cl_3_32 : (e3) * (e3 * e2) = e2 := by
  conv_lhs => arg 2; rw [ident_32]
  rw [mul_3_7]
lemma cl_3_13 : (e3) * (e1 * e3) = (-e1) := by
  conv_lhs => arg 2; rw [ident_13]
  rw [mul_3_8]
lemma cl_3_21 : (e3) * (e2 * e1) = (-dual0) := by
  conv_lhs => arg 2; rw [ident_21]
  rw [mul_3_9]
lemma cl_3_123 : (e3) * (e1 * e2 * e3) = (-bK) := by
  conv_lhs => arg 2; rw [ident_123]
  rw [mul_3_10]
lemma cl_3_032 : (e3) * (e0 * e3 * e2) = (-biJ) := by
  conv_lhs => arg 2; rw [ident_032]
  rw [mul_3_11]
lemma cl_3_013 : (e3) * (e0 * e1 * e3) = biI := by
  conv_lhs => arg 2; rw [ident_013]
  rw [mul_3_12]
lemma cl_3_021 : (e3) * (e0 * e2 * e1) = pseudoscalar := by
  conv_lhs => arg 2; rw [ident_021]
  rw [mul_3_13]
lemma cl_3_0123 : (e3) * (e0 * e1 * e2 * e3) = dual3 := by
  conv_lhs => arg 2; rw [ident_0123]
  rw [mul_3_14]
lemma cl_01_0 : (e0 * e1) * (e0) = e1 := by
  conv_lhs => arg 1; rw [ident_01]
  rw [mul_4_0]
lemma cl_01_1 : (e0 * e1) * (e1) = e0 := by
  conv_lhs => arg 1; rw [ident_01]
  rw [mul_4_1]
lemma cl_01_2 : (e0 * e1) * (e2) = (-dual3) := by
  conv_lhs => arg 1; rw [ident_01]
  rw [mul_4_2]
lemma cl_01_3 : (e0 * e1) * (e3) = dual2 := by
  conv_lhs => arg 1; rw [ident_01]
  rw [mul_4_3]
lemma cl_01_01 : (e0 * e1) * (e0 * e1) = (1 : Bi) := by
  conv_lhs => arg 1; rw [ident_01]
  conv_lhs => arg 2; rw [ident_01]
  rw [mul_4_4]
lemma cl_01_02 : (e0 * e1) * (e0 * e2) = (-bK) := by
  conv_lhs => arg 1; rw [ident_01]
  conv_lhs => arg 2; rw [ident_02]
  rw [mul_4_5]
lemma cl_01_03 : (e0 * e1) * (e0 * e3) = bJ := by
  conv_lhs => arg 1; rw [ident_01]
  conv_lhs => arg 2; rw [ident_03]
  rw [mul_4_6]
lemma cl_01_32 : (e0 * e1) * (e3 * e2) = (-pseudoscalar) := by
  conv_lhs => arg 1; rw [ident_01]
  conv_lhs => arg 2; rw [ident_32]
  rw [mul_4_7]
lemma cl_01_13 : (e0 * e1) * (e1 * e3) = biK := by
  conv_lhs => arg 1; rw [ident_01]
  conv_lhs => arg 2; rw [ident_13]
  rw [mul_4_8]
lemma cl_01_21 : (e0 * e1) * (e2 * e1) = (-biJ) := by
  conv_lhs => arg 1; rw [ident_01]
  conv_lhs => arg 2; rw [ident_21]
  rw [mul_4_9]
lemma cl_01_123 : (e0 * e1) * (e1 * e2 * e3) = (-dual1) := by
  conv_lhs => arg 1; rw [ident_01]
  conv_lhs => arg 2; rw [ident_123]
  rw [mul_4_10]
lemma cl_01_032 : (e0 * e1) * (e0 * e3 * e2) = (-dual0) := by
  conv_lhs => arg 1; rw [ident_01]
  conv_lhs => arg 2; rw [ident_032]
  rw [mul_4_11]
lemma cl_01_013 : (e0 * e1) * (e0 * e1 * e3) = e3 := by
  conv_lhs => arg 1; rw [ident_01]
  conv_lhs => arg 2; rw [ident_013]
  rw [mul_4_12]
lemma cl_01_021 : (e0 * e1) * (e0 * e2 * e1) = (-e2) := by
  conv_lhs => arg 1; rw [ident_01]
  conv_lhs => arg 2; rw [ident_021]
  rw [mul_4_13]
lemma cl_01_0123 : (e0 * e1) * (e0 * e1 * e2 * e3) = (-bI) := by
  conv_lhs => arg 1; rw [ident_01]
  conv_lhs => arg 2; rw [ident_0123]
  rw [mul_4_14]
lemma cl_02_0 : (e0 * e2) * (e0) = e2 := by
  conv_lhs => arg 1; rw [ident_02]
  rw [mul_5_0]
lemma cl_02_1 : (e0 * e2) * (e1) = dual3 := by
  conv_lhs => arg 1; rw [ident_02]
  rw [mul_5_1]
lemma cl_02_2 : (e0 * e2) * (e2) = e0 := by
  conv_lhs => arg 1; rw [ident_02]
  rw [mul_5_2]
lemma cl_02_3 : (e0 * e2) * (e3) = (-dual1) := by
  conv_lhs => arg 1; rw [ident_02]
  rw [mul_5_3]
lemma cl_02_01 : (e0 * e2) * (e0 * e1) = bK := by
  conv_lhs => arg 1; rw [ident_02]
  conv_lhs => arg 2; rw [ident_01]
  rw [mul_5_4]
lemma cl_02_02 : (e0 * e2) * (e0 * e2) = (1 : Bi) := by
  conv_lhs => arg 1; rw [ident_02]
  conv_lhs => arg 2; rw [ident_02]
  rw [mul_5_5]
lemma cl_02_03 : (e0 * e2) * (e0 * e3) = (-bI) := by
  conv_lhs => arg 1; rw [ident_02]
  conv_lhs => arg 2; rw [ident_03]
  rw [mul_5_6]
lemma cl_02_32 : (e0 * e2) * (e3 * e2) = (-biK) := by
  conv_lhs => arg 1; rw [ident_02]
  conv_lhs => arg 2; rw [ident_32]
  rw [mul_5_7]
lemma cl_02_13 : (e0 * e2) * (e1 * e3) = (-pseudoscalar) := by
  conv_lhs => arg 1; rw [ident_02]
  conv_lhs => arg 2; rw [ident_13]
  rw [mul_5_8]
lemma cl_02_21 : (e0 * e2) * (e2 * e1) = biI := by
  conv_lhs => arg 1; rw [ident_02]
  conv_lhs => arg 2; rw [ident_21]
  rw [mul_5_9]
lemma cl_02_123 : (e0 * e2) * (e1 * e2 * e3) = (-dual2) := by
  conv_lhs => arg 1; rw [ident_02]
  conv_lhs => arg 2; rw [ident_123]
  rw [mul_5_10]
lemma cl_02_032 : (e0 * e2) * (e0 * e3 * e2) = (-e3) := by
  conv_lhs => arg 1; rw [ident_02]
  conv_lhs => arg 2; rw [ident_032]
  rw [mul_5_11]
lemma cl_02_013 : (e0 * e2) * (e0 * e1 * e3) = (-dual0) := by
  conv_lhs => arg 1; rw [ident_02]
  conv_lhs => arg 2; rw [ident_013]
  rw [mul_5_12]
lemma cl_02_021 : (e0 * e2) * (e0 * e2 * e1) = e1 := by
  conv_lhs => arg 1; rw [ident_02]
  conv_lhs => arg 2; rw [ident_021]
  rw [mul_5_13]
lemma cl_02_0123 : (e0 * e2) * (e0 * e1 * e2 * e3) = (-bJ) := by
  conv_lhs => arg 1; rw [ident_02]
  conv_lhs => arg 2; rw [ident_0123]
  rw [mul_5_14]
lemma cl_03_0 : (e0 * e3) * (e0) = e3 := by
  conv_lhs => arg 1; rw [ident_03]
  rw [mul_6_0]
lemma cl_03_1 : (e0 * e3) * (e1) = (-dual2) := by
  conv_lhs => arg 1; rw [ident_03]
  rw [mul_6_1]
lemma cl_03_2 : (e0 * e3) * (e2) = dual1 := by
  conv_lhs => arg 1; rw [ident_03]
  rw [mul_6_2]
lemma cl_03_3 : (e0 * e3) * (e3) = e0 := by
  conv_lhs => arg 1; rw [ident_03]
  rw [mul_6_3]
lemma cl_03_01 : (e0 * e3) * (e0 * e1) = (-bJ) := by
  conv_lhs => arg 1; rw [ident_03]
  conv_lhs => arg 2; rw [ident_01]
  rw [mul_6_4]
lemma cl_03_02 : (e0 * e3) * (e0 * e2) = bI := by
  conv_lhs => arg 1; rw [ident_03]
  conv_lhs => arg 2; rw [ident_02]
  rw [mul_6_5]
lemma cl_03_03 : (e0 * e3) * (e0 * e3) = (1 : Bi) := by
  conv_lhs => arg 1; rw [ident_03]
  conv_lhs => arg 2; rw [ident_03]
  rw [mul_6_6]
lemma cl_03_32 : (e0 * e3) * (e3 * e2) = biJ := by
  conv_lhs => arg 1; rw [ident_03]
  conv_lhs => arg 2; rw [ident_32]
  rw [mul_6_7]
lemma cl_03_13 : (e0 * e3) * (e1 * e3) = (-biI) := by
  conv_lhs => arg 1; rw [ident_03]
  conv_lhs => arg 2; rw [ident_13]
  rw [mul_6_8]
lemma cl_03_21 : (e0 * e3) * (e2 * e1) = (-pseudoscalar) := by
  conv_lhs => arg 1; rw [ident_03]
  conv_lhs => arg 2; rw [ident_21]
  rw [mul_6_9]
lemma cl_03_123 : (e0 * e3) * (e1 * e2 * e3) = (-dual3) := by
  conv_lhs => arg 1; rw [ident_03]
  conv_lhs => arg 2; rw [ident_123]
  rw [mul_6_10]
lemma cl_03_032 : (e0 * e3) * (e0 * e3 * e2) = e2 := by
  conv_lhs => arg 1; rw [ident_03]
  conv_lhs => arg 2; rw [ident_032]
  rw [mul_6_11]
lemma cl_03_013 : (e0 * e3) * (e0 * e1 * e3) = (-e1) := by
  conv_lhs => arg 1; rw [ident_03]
  conv_lhs => arg 2; rw [ident_013]
  rw [mul_6_12]
lemma cl_03_021 : (e0 * e3) * (e0 * e2 * e1) = (-dual0) := by
  conv_lhs => arg 1; rw [ident_03]
  conv_lhs => arg 2; rw [ident_021]
  rw [mul_6_13]
lemma cl_03_0123 : (e0 * e3) * (e0 * e1 * e2 * e3) = (-bK) := by
  conv_lhs => arg 1; rw [ident_03]
  conv_lhs => arg 2; rw [ident_0123]
  rw [mul_6_14]
lemma cl_32_0 : (e3 * e2) * (e0) = dual1 := by
  conv_lhs => arg 1; rw [ident_32]
  rw [mul_7_0]
lemma cl_32_1 : (e3 * e2) * (e1) = (-dual0) := by
  conv_lhs => arg 1; rw [ident_32]
  rw [mul_7_1]
lemma cl_32_2 : (e3 * e2) * (e2) = e3 := by
  conv_lhs => arg 1; rw [ident_32]
  rw [mul_7_2]
lemma cl_32_3 : (e3 * e2) * (e3) = (-e2) := by
  conv_lhs => arg 1; rw [ident_32]
  rw [mul_7_3]
lemma cl_32_01 : (e3 * e2) * (e0 * e1) = (-pseudoscalar) := by
  conv_lhs => arg 1; rw [ident_32]
  conv_lhs => arg 2; rw [ident_01]
  rw [mul_7_4]
lemma cl_32_02 : (e3 * e2) * (e0 * e2) = biK := by
  conv_lhs => arg 1; rw [ident_32]
  conv_lhs => arg 2; rw [ident_02]
  rw [mul_7_5]
lemma cl_32_03 : (e3 * e2) * (e0 * e3) = (-biJ) := by
  conv_lhs => arg 1; rw [ident_32]
  conv_lhs => arg 2; rw [ident_03]
  rw [mul_7_6]
lemma cl_32_32 : (e3 * e2) * (e3 * e2) = (-1 : Bi) := by
  conv_lhs => arg 1; rw [ident_32]
  conv_lhs => arg 2; rw [ident_32]
  rw [mul_7_7]
lemma cl_32_13 : (e3 * e2) * (e1 * e3) = bK := by
  conv_lhs => arg 1; rw [ident_32]
  conv_lhs => arg 2; rw [ident_13]
  rw [mul_7_8]
lemma cl_32_21 : (e3 * e2) * (e2 * e1) = (-bJ) := by
  conv_lhs => arg 1; rw [ident_32]
  conv_lhs => arg 2; rw [ident_21]
  rw [mul_7_9]
lemma cl_32_123 : (e3 * e2) * (e1 * e2 * e3) = e1 := by
  conv_lhs => arg 1; rw [ident_32]
  conv_lhs => arg 2; rw [ident_123]
  rw [mul_7_10]
lemma cl_32_032 : (e3 * e2) * (e0 * e3 * e2) = (-e0) := by
  conv_lhs => arg 1; rw [ident_32]
  conv_lhs => arg 2; rw [ident_032]
  rw [mul_7_11]
lemma cl_32_013 : (e3 * e2) * (e0 * e1 * e3) = dual3 := by
  conv_lhs => arg 1; rw [ident_32]
  conv_lhs => arg 2; rw [ident_013]
  rw [mul_7_12]
lemma cl_32_021 : (e3 * e2) * (e0 * e2 * e1) = (-dual2) := by
  conv_lhs => arg 1; rw [ident_32]
  conv_lhs => arg 2; rw [ident_021]
  rw [mul_7_13]
lemma cl_32_0123 : (e3 * e2) * (e0 * e1 * e2 * e3) = biI := by
  conv_lhs => arg 1; rw [ident_32]
  conv_lhs => arg 2; rw [ident_0123]
  rw [mul_7_14]
lemma cl_13_0 : (e1 * e3) * (e0) = dual2 := by
  conv_lhs => arg 1; rw [ident_13]
  rw [mul_8_0]
lemma cl_13_1 : (e1 * e3) * (e1) = (-e3) := by
  conv_lhs => arg 1; rw [ident_13]
  rw [mul_8_1]
lemma cl_13_2 : (e1 * e3) * (e2) = (-dual0) := by
  conv_lhs => arg 1; rw [ident_13]
  rw [mul_8_2]
lemma cl_13_3 : (e1 * e3) * (e3) = e1 := by
  conv_lhs => arg 1; rw [ident_13]
  rw [mul_8_3]
lemma cl_13_01 : (e1 * e3) * (e0 * e1) = (-biK) := by
  conv_lhs => arg 1; rw [ident_13]
  conv_lhs => arg 2; rw [ident_01]
  rw [mul_8_4]
lemma cl_13_02 : (e1 * e3) * (e0 * e2) = (-pseudoscalar) := by
  conv_lhs => arg 1; rw [ident_13]
  conv_lhs => arg 2; rw [ident_02]
  rw [mul_8_5]
lemma cl_13_03 : (e1 * e3) * (e0 * e3) = biI := by
  conv_lhs => arg 1; rw [ident_13]
  conv_lhs => arg 2; rw [ident_03]
  rw [mul_8_6]
lemma cl_13_32 : (e1 * e3) * (e3 * e2) = (-bK) := by
  conv_lhs => arg 1; rw [ident_13]
  conv_lhs => arg 2; rw [ident_32]
  rw [mul_8_7]
lemma cl_13_13 : (e1 * e3) * (e1 * e3) = (-1 : Bi) := by
  conv_lhs => arg 1; rw [ident_13]
  conv_lhs => arg 2; rw [ident_13]
  rw [mul_8_8]
lemma cl_13_21 : (e1 * e3) * (e2 * e1) = bI := by
  conv_lhs => arg 1; rw [ident_13]
  conv_lhs => arg 2; rw [ident_21]
  rw [mul_8_9]
lemma cl_13_123 : (e1 * e3) * (e1 * e2 * e3) = e2 := by
  conv_lhs => arg 1; rw [ident_13]
  conv_lhs => arg 2; rw [ident_123]
  rw [mul_8_10]
lemma cl_13_032 : (e1 * e3) * (e0 * e3 * e2) = (-dual3) := by
  conv_lhs => arg 1; rw [ident_13]
  conv_lhs => arg 2; rw [ident_032]
  rw [mul_8_11]
lemma cl_13_013 : (e1 * e3) * (e0 * e1 * e3) = (-e0) := by
  conv_lhs => arg 1; rw [ident_13]
  conv_lhs => arg 2; rw [ident_013]
  rw [mul_8_12]
lemma cl_13_021 : (e1 * e3) * (e0 * e2 * e1) = dual1 := by
  conv_lhs => arg 1; rw [ident_13]
  conv_lhs => arg 2; rw [ident_021]
  rw [mul_8_13]
lemma cl_13_0123 : (e1 * e3) * (e0 * e1 * e2 * e3) = biJ := by
  conv_lhs => arg 1; rw [ident_13]
  conv_lhs => arg 2; rw [ident_0123]
  rw [mul_8_14]
lemma cl_21_0 : (e2 * e1) * (e0) = dual3 := by
  conv_lhs => arg 1; rw [ident_21]
  rw [mul_9_0]
lemma cl_21_1 : (e2 * e1) * (e1) = e2 := by
  conv_lhs => arg 1; rw [ident_21]
  rw [mul_9_1]
lemma cl_21_2 : (e2 * e1) * (e2) = (-e1) := by
  conv_lhs => arg 1; rw [ident_21]
  rw [mul_9_2]
lemma cl_21_3 : (e2 * e1) * (e3) = (-dual0) := by
  conv_lhs => arg 1; rw [ident_21]
  rw [mul_9_3]
lemma cl_21_01 : (e2 * e1) * (e0 * e1) = biJ := by
  conv_lhs => arg 1; rw [ident_21]
  conv_lhs => arg 2; rw [ident_01]
  rw [mul_9_4]
lemma cl_21_02 : (e2 * e1) * (e0 * e2) = (-biI) := by
  conv_lhs => arg 1; rw [ident_21]
  conv_lhs => arg 2; rw [ident_02]
  rw [mul_9_5]
lemma cl_21_03 : (e2 * e1) * (e0 * e3) = (-pseudoscalar) := by
  conv_lhs => arg 1; rw [ident_21]
  conv_lhs => arg 2; rw [ident_03]
  rw [mul_9_6]
lemma cl_21_32 : (e2 * e1) * (e3 * e2) = bJ := by
  conv_lhs => arg 1; rw [ident_21]
  conv_lhs => arg 2; rw [ident_32]
  rw [mul_9_7]
lemma cl_21_13 : (e2 * e1) * (e1 * e3) = (-bI) := by
  conv_lhs => arg 1; rw [ident_21]
  conv_lhs => arg 2; rw [ident_13]
  rw [mul_9_8]
lemma cl_21_21 : (e2 * e1) * (e2 * e1) = (-1 : Bi) := by
  conv_lhs => arg 1; rw [ident_21]
  conv_lhs => arg 2; rw [ident_21]
  rw [mul_9_9]
lemma cl_21_123 : (e2 * e1) * (e1 * e2 * e3) = e3 := by
  conv_lhs => arg 1; rw [ident_21]
  conv_lhs => arg 2; rw [ident_123]
  rw [mul_9_10]
lemma cl_21_032 : (e2 * e1) * (e0 * e3 * e2) = dual2 := by
  conv_lhs => arg 1; rw [ident_21]
  conv_lhs => arg 2; rw [ident_032]
  rw [mul_9_11]
lemma cl_21_013 : (e2 * e1) * (e0 * e1 * e3) = (-dual1) := by
  conv_lhs => arg 1; rw [ident_21]
  conv_lhs => arg 2; rw [ident_013]
  rw [mul_9_12]
lemma cl_21_021 : (e2 * e1) * (e0 * e2 * e1) = (-e0) := by
  conv_lhs => arg 1; rw [ident_21]
  conv_lhs => arg 2; rw [ident_021]
  rw [mul_9_13]
lemma cl_21_0123 : (e2 * e1) * (e0 * e1 * e2 * e3) = biK := by
  conv_lhs => arg 1; rw [ident_21]
  conv_lhs => arg 2; rw [ident_0123]
  rw [mul_9_14]
lemma cl_123_0 : (e1 * e2 * e3) * (e0) = (-pseudoscalar) := by
  conv_lhs => arg 1; rw [ident_123]
  rw [mul_10_0]
lemma cl_123_1 : (e1 * e2 * e3) * (e1) = (-bI) := by
  conv_lhs => arg 1; rw [ident_123]
  rw [mul_10_1]
lemma cl_123_2 : (e1 * e2 * e3) * (e2) = (-bJ) := by
  conv_lhs => arg 1; rw [ident_123]
  rw [mul_10_2]
lemma cl_123_3 : (e1 * e2 * e3) * (e3) = (-bK) := by
  conv_lhs => arg 1; rw [ident_123]
  rw [mul_10_3]
lemma cl_123_01 : (e1 * e2 * e3) * (e0 * e1) = dual1 := by
  conv_lhs => arg 1; rw [ident_123]
  conv_lhs => arg 2; rw [ident_01]
  rw [mul_10_4]
lemma cl_123_02 : (e1 * e2 * e3) * (e0 * e2) = dual2 := by
  conv_lhs => arg 1; rw [ident_123]
  conv_lhs => arg 2; rw [ident_02]
  rw [mul_10_5]
lemma cl_123_03 : (e1 * e2 * e3) * (e0 * e3) = dual3 := by
  conv_lhs => arg 1; rw [ident_123]
  conv_lhs => arg 2; rw [ident_03]
  rw [mul_10_6]
lemma cl_123_32 : (e1 * e2 * e3) * (e3 * e2) = e1 := by
  conv_lhs => arg 1; rw [ident_123]
  conv_lhs => arg 2; rw [ident_32]
  rw [mul_10_7]
lemma cl_123_13 : (e1 * e2 * e3) * (e1 * e3) = e2 := by
  conv_lhs => arg 1; rw [ident_123]
  conv_lhs => arg 2; rw [ident_13]
  rw [mul_10_8]
lemma cl_123_21 : (e1 * e2 * e3) * (e2 * e1) = e3 := by
  conv_lhs => arg 1; rw [ident_123]
  conv_lhs => arg 2; rw [ident_21]
  rw [mul_10_9]
lemma cl_123_123 : (e1 * e2 * e3) * (e1 * e2 * e3) = (-1 : Bi) := by
  conv_lhs => arg 1; rw [ident_123]
  conv_lhs => arg 2; rw [ident_123]
  rw [mul_10_10]
lemma cl_123_032 : (e1 * e2 * e3) * (e0 * e3 * e2) = (-biI) := by
  conv_lhs => arg 1; rw [ident_123]
  conv_lhs => arg 2; rw [ident_032]
  rw [mul_10_11]
lemma cl_123_013 : (e1 * e2 * e3) * (e0 * e1 * e3) = (-biJ) := by
  conv_lhs => arg 1; rw [ident_123]
  conv_lhs => arg 2; rw [ident_013]
  rw [mul_10_12]
lemma cl_123_021 : (e1 * e2 * e3) * (e0 * e2 * e1) = (-biK) := by
  conv_lhs => arg 1; rw [ident_123]
  conv_lhs => arg 2; rw [ident_021]
  rw [mul_10_13]
lemma cl_123_0123 : (e1 * e2 * e3) * (e0 * e1 * e2 * e3) = e0 := by
  conv_lhs => arg 1; rw [ident_123]
  conv_lhs => arg 2; rw [ident_0123]
  rw [mul_10_14]
lemma cl_032_0 : (e0 * e3 * e2) * (e0) = (-bI) := by
  conv_lhs => arg 1; rw [ident_032]
  rw [mul_11_0]
lemma cl_032_1 : (e0 * e3 * e2) * (e1) = (-pseudoscalar) := by
  conv_lhs => arg 1; rw [ident_032]
  rw [mul_11_1]
lemma cl_032_2 : (e0 * e3 * e2) * (e2) = biK := by
  conv_lhs => arg 1; rw [ident_032]
  rw [mul_11_2]
lemma cl_032_3 : (e0 * e3 * e2) * (e3) = (-biJ) := by
  conv_lhs => arg 1; rw [ident_032]
  rw [mul_11_3]
lemma cl_032_01 : (e0 * e3 * e2) * (e0 * e1) = dual0 := by
  conv_lhs => arg 1; rw [ident_032]
  conv_lhs => arg 2; rw [ident_01]
  rw [mul_11_4]
lemma cl_032_02 : (e0 * e3 * e2) * (e0 * e2) = (-e3) := by
  conv_lhs => arg 1; rw [ident_032]
  conv_lhs => arg 2; rw [ident_02]
  rw [mul_11_5]
lemma cl_032_03 : (e0 * e3 * e2) * (e0 * e3) = e2 := by
  conv_lhs => arg 1; rw [ident_032]
  conv_lhs => arg 2; rw [ident_03]
  rw [mul_11_6]
lemma cl_032_32 : (e0 * e3 * e2) * (e3 * e2) = (-e0) := by
  conv_lhs => arg 1; rw [ident_032]
  conv_lhs => arg 2; rw [ident_32]
  rw [mul_11_7]
lemma cl_032_13 : (e0 * e3 * e2) * (e1 * e3) = dual3 := by
  conv_lhs => arg 1; rw [ident_032]
  conv_lhs => arg 2; rw [ident_13]
  rw [mul_11_8]
lemma cl_032_21 : (e0 * e3 * e2) * (e2 * e1) = (-dual2) := by
  conv_lhs => arg 1; rw [ident_032]
  conv_lhs => arg 2; rw [ident_21]
  rw [mul_11_9]
lemma cl_032_123 : (e0 * e3 * e2) * (e1 * e2 * e3) = biI := by
  conv_lhs => arg 1; rw [ident_032]
  conv_lhs => arg 2; rw [ident_123]
  rw [mul_11_10]
lemma cl_032_032 : (e0 * e3 * e2) * (e0 * e3 * e2) = (1 : Bi) := by
  conv_lhs => arg 1; rw [ident_032]
  conv_lhs => arg 2; rw [ident_032]
  rw [mul_11_11]
lemma cl_032_013 : (e0 * e3 * e2) * (e0 * e1 * e3) = (-bK) := by
  conv_lhs => arg 1; rw [ident_032]
  conv_lhs => arg 2; rw [ident_013]
  rw [mul_11_12]
lemma cl_032_021 : (e0 * e3 * e2) * (e0 * e2 * e1) = bJ := by
  conv_lhs => arg 1; rw [ident_032]
  conv_lhs => arg 2; rw [ident_021]
  rw [mul_11_13]
lemma cl_032_0123 : (e0 * e3 * e2) * (e0 * e1 * e2 * e3) = (-e1) := by
  conv_lhs => arg 1; rw [ident_032]
  conv_lhs => arg 2; rw [ident_0123]
  rw [mul_11_14]
lemma cl_013_0 : (e0 * e1 * e3) * (e0) = (-bJ) := by
  conv_lhs => arg 1; rw [ident_013]
  rw [mul_12_0]
lemma cl_013_1 : (e0 * e1 * e3) * (e1) = (-biK) := by
  conv_lhs => arg 1; rw [ident_013]
  rw [mul_12_1]
lemma cl_013_2 : (e0 * e1 * e3) * (e2) = (-pseudoscalar) := by
  conv_lhs => arg 1; rw [ident_013]
  rw [mul_12_2]
lemma cl_013_3 : (e0 * e1 * e3) * (e3) = biI := by
  conv_lhs => arg 1; rw [ident_013]
  rw [mul_12_3]
lemma cl_013_01 : (e0 * e1 * e3) * (e0 * e1) = e3 := by
  conv_lhs => arg 1; rw [ident_013]
  conv_lhs => arg 2; rw [ident_01]
  rw [mul_12_4]
lemma cl_013_02 : (e0 * e1 * e3) * (e0 * e2) = dual0 := by
  conv_lhs => arg 1; rw [ident_013]
  conv_lhs => arg 2; rw [ident_02]
  rw [mul_12_5]
lemma cl_013_03 : (e0 * e1 * e3) * (e0 * e3) = (-e1) := by
  conv_lhs => arg 1; rw [ident_013]
  conv_lhs => arg 2; rw [ident_03]
  rw [mul_12_6]
lemma cl_013_32 : (e0 * e1 * e3) * (e3 * e2) = (-dual3) := by
  conv_lhs => arg 1; rw [ident_013]
  conv_lhs => arg 2; rw [ident_32]
  rw [mul_12_7]
lemma cl_013_13 : (e0 * e1 * e3) * (e1 * e3) = (-e0) := by
  conv_lhs => arg 1; rw [ident_013]
  conv_lhs => arg 2; rw [ident_13]
  rw [mul_12_8]
lemma cl_013_21 : (e0 * e1 * e3) * (e2 * e1) = dual1 := by
  conv_lhs => arg 1; rw [ident_013]
  conv_lhs => arg 2; rw [ident_21]
  rw [mul_12_9]
lemma cl_013_123 : (e0 * e1 * e3) * (e1 * e2 * e3) = biJ := by
  conv_lhs => arg 1; rw [ident_013]
  conv_lhs => arg 2; rw [ident_123]
  rw [mul_12_10]
lemma cl_013_032 : (e0 * e1 * e3) * (e0 * e3 * e2) = bK := by
  conv_lhs => arg 1; rw [ident_013]
  conv_lhs => arg 2; rw [ident_032]
  rw [mul_12_11]
lemma cl_013_013 : (e0 * e1 * e3) * (e0 * e1 * e3) = (1 : Bi) := by
  conv_lhs => arg 1; rw [ident_013]
  conv_lhs => arg 2; rw [ident_013]
  rw [mul_12_12]
lemma cl_013_021 : (e0 * e1 * e3) * (e0 * e2 * e1) = (-bI) := by
  conv_lhs => arg 1; rw [ident_013]
  conv_lhs => arg 2; rw [ident_021]
  rw [mul_12_13]
lemma cl_013_0123 : (e0 * e1 * e3) * (e0 * e1 * e2 * e3) = (-e2) := by
  conv_lhs => arg 1; rw [ident_013]
  conv_lhs => arg 2; rw [ident_0123]
  rw [mul_12_14]
lemma cl_021_0 : (e0 * e2 * e1) * (e0) = (-bK) := by
  conv_lhs => arg 1; rw [ident_021]
  rw [mul_13_0]
lemma cl_021_1 : (e0 * e2 * e1) * (e1) = biJ := by
  conv_lhs => arg 1; rw [ident_021]
  rw [mul_13_1]
lemma cl_021_2 : (e0 * e2 * e1) * (e2) = (-biI) := by
  conv_lhs => arg 1; rw [ident_021]
  rw [mul_13_2]
lemma cl_021_3 : (e0 * e2 * e1) * (e3) = (-pseudoscalar) := by
  conv_lhs => arg 1; rw [ident_021]
  rw [mul_13_3]
lemma cl_021_01 : (e0 * e2 * e1) * (e0 * e1) = (-e2) := by
  conv_lhs => arg 1; rw [ident_021]
  conv_lhs => arg 2; rw [ident_01]
  rw [mul_13_4]
lemma cl_021_02 : (e0 * e2 * e1) * (e0 * e2) = e1 := by
  conv_lhs => arg 1; rw [ident_021]
  conv_lhs => arg 2; rw [ident_02]
  rw [mul_13_5]
lemma cl_021_03 : (e0 * e2 * e1) * (e0 * e3) = dual0 := by
  conv_lhs => arg 1; rw [ident_021]
  conv_lhs => arg 2; rw [ident_03]
  rw [mul_13_6]
lemma cl_021_32 : (e0 * e2 * e1) * (e3 * e2) = dual2 := by
  conv_lhs => arg 1; rw [ident_021]
  conv_lhs => arg 2; rw [ident_32]
  rw [mul_13_7]
lemma cl_021_13 : (e0 * e2 * e1) * (e1 * e3) = (-dual1) := by
  conv_lhs => arg 1; rw [ident_021]
  conv_lhs => arg 2; rw [ident_13]
  rw [mul_13_8]
lemma cl_021_21 : (e0 * e2 * e1) * (e2 * e1) = (-e0) := by
  conv_lhs => arg 1; rw [ident_021]
  conv_lhs => arg 2; rw [ident_21]
  rw [mul_13_9]
lemma cl_021_123 : (e0 * e2 * e1) * (e1 * e2 * e3) = biK := by
  conv_lhs => arg 1; rw [ident_021]
  conv_lhs => arg 2; rw [ident_123]
  rw [mul_13_10]
lemma cl_021_032 : (e0 * e2 * e1) * (e0 * e3 * e2) = (-bJ) := by
  conv_lhs => arg 1; rw [ident_021]
  conv_lhs => arg 2; rw [ident_032]
  rw [mul_13_11]
lemma cl_021_013 : (e0 * e2 * e1) * (e0 * e1 * e3) = bI := by
  conv_lhs => arg 1; rw [ident_021]
  conv_lhs => arg 2; rw [ident_013]
  rw [mul_13_12]
lemma cl_021_021 : (e0 * e2 * e1) * (e0 * e2 * e1) = (1 : Bi) := by
  conv_lhs => arg 1; rw [ident_021]
  conv_lhs => arg 2; rw [ident_021]
  rw [mul_13_13]
lemma cl_021_0123 : (e0 * e2 * e1) * (e0 * e1 * e2 * e3) = (-e3) := by
  conv_lhs => arg 1; rw [ident_021]
  conv_lhs => arg 2; rw [ident_0123]
  rw [mul_13_14]
lemma cl_0123_0 : (e0 * e1 * e2 * e3) * (e0) = dual0 := by
  conv_lhs => arg 1; rw [ident_0123]
  rw [mul_14_0]
lemma cl_0123_1 : (e0 * e1 * e2 * e3) * (e1) = (-dual1) := by
  conv_lhs => arg 1; rw [ident_0123]
  rw [mul_14_1]
lemma cl_0123_2 : (e0 * e1 * e2 * e3) * (e2) = (-dual2) := by
  conv_lhs => arg 1; rw [ident_0123]
  rw [mul_14_2]
lemma cl_0123_3 : (e0 * e1 * e2 * e3) * (e3) = (-dual3) := by
  conv_lhs => arg 1; rw [ident_0123]
  rw [mul_14_3]
lemma cl_0123_01 : (e0 * e1 * e2 * e3) * (e0 * e1) = (-bI) := by
  conv_lhs => arg 1; rw [ident_0123]
  conv_lhs => arg 2; rw [ident_01]
  rw [mul_14_4]
lemma cl_0123_02 : (e0 * e1 * e2 * e3) * (e0 * e2) = (-bJ) := by
  conv_lhs => arg 1; rw [ident_0123]
  conv_lhs => arg 2; rw [ident_02]
  rw [mul_14_5]
lemma cl_0123_03 : (e0 * e1 * e2 * e3) * (e0 * e3) = (-bK) := by
  conv_lhs => arg 1; rw [ident_0123]
  conv_lhs => arg 2; rw [ident_03]
  rw [mul_14_6]
lemma cl_0123_32 : (e0 * e1 * e2 * e3) * (e3 * e2) = biI := by
  conv_lhs => arg 1; rw [ident_0123]
  conv_lhs => arg 2; rw [ident_32]
  rw [mul_14_7]
lemma cl_0123_13 : (e0 * e1 * e2 * e3) * (e1 * e3) = biJ := by
  conv_lhs => arg 1; rw [ident_0123]
  conv_lhs => arg 2; rw [ident_13]
  rw [mul_14_8]
lemma cl_0123_21 : (e0 * e1 * e2 * e3) * (e2 * e1) = biK := by
  conv_lhs => arg 1; rw [ident_0123]
  conv_lhs => arg 2; rw [ident_21]
  rw [mul_14_9]
lemma cl_0123_123 : (e0 * e1 * e2 * e3) * (e1 * e2 * e3) = (-e0) := by
  conv_lhs => arg 1; rw [ident_0123]
  conv_lhs => arg 2; rw [ident_123]
  rw [mul_14_10]
lemma cl_0123_032 : (e0 * e1 * e2 * e3) * (e0 * e3 * e2) = e1 := by
  conv_lhs => arg 1; rw [ident_0123]
  conv_lhs => arg 2; rw [ident_032]
  rw [mul_14_11]
lemma cl_0123_013 : (e0 * e1 * e2 * e3) * (e0 * e1 * e3) = e2 := by
  conv_lhs => arg 1; rw [ident_0123]
  conv_lhs => arg 2; rw [ident_013]
  rw [mul_14_12]
lemma cl_0123_021 : (e0 * e1 * e2 * e3) * (e0 * e2 * e1) = e3 := by
  conv_lhs => arg 1; rw [ident_0123]
  conv_lhs => arg 2; rw [ident_021]
  rw [mul_14_13]
lemma cl_0123_0123 : (e0 * e1 * e2 * e3) * (e0 * e1 * e2 * e3) = (-1 : Bi) := by
  conv_lhs => arg 1; rw [ident_0123]
  conv_lhs => arg 2; rw [ident_0123]
  rw [mul_14_14]

end DoubleSpacetimeTheory

