module

public import C36aUB.FastDomainBridge
public import C36aUB.Cert.Params
public import C36aUB.Cert.SinEvalP3Data
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import C36aUB.Cert.DBV_dbv_g4_std_Data

@[expose] public section

namespace SpherePacking4DC36a.Cert

open scoped BigOperators

private theorem sin_p3_huR (x y z : ℝ) :
    (15842 : ℝ) * ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) = evalCheb3List sin_uR x y z  := by
  simp only [sin_uR, evalCheb3List, chebT]; push_cast; ring

private theorem sin_p3_hvR (x y z : ℝ) :
    (15842 : ℝ) * ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) = evalCheb3List sin_vR x y z  := by
  simp only [sin_vR, evalCheb3List, chebT]; push_cast; ring

private theorem sin_p3_htR (x y z : ℝ) :
    (32444416 : ℝ) * ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500)) = evalCheb3List sin_tR x y z  := by
  simp only [sin_tR, evalCheb3List, chebT]; push_cast; ring

private theorem sin_p3_hru (x y z : ℝ) :
    (7921 : ℝ) * (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) = evalCheb3List sin_ru x y z  := by
  simp only [sin_ru, evalCheb3List, chebT]; push_cast; ring

private theorem sin_p3_hrv (x y z : ℝ) :
    (7921 : ℝ) * (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) = evalCheb3List sin_rv x y z  := by
  simp only [sin_rv, evalCheb3List, chebT]; push_cast; ring

private theorem sin_p3_huvR (x y z : ℝ) :
    (250968964 : ℝ) * (((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) * ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500))) = evalCheb3List sin_uvR x y z := by
  have huR := sin_p3_huR x y z
  have hvR := sin_p3_hvR x y z
  have hm := evalCheb3_mul_eq_fast sin_uR sin_vR sin_uvR 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  rw [← huR, ← hvR] at hm; push_cast at hm; linarith

private theorem sin_p3_hTu0 (x y z : ℝ) :
    (31181719929966183601 : ℝ) * chebT 0 (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) = evalCheb3List sin_Tu_0 x y z := by
  simp only [chebT, sin_Tu_0, evalCheb3List]; push_cast; ring

private theorem sin_p3_hTu1 (x y z : ℝ) :
    (31181719929966183601 : ℝ) * chebT 1 (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) = evalCheb3List sin_Tu_1 x y z := by
  have hru := sin_p3_hru x y z
  have hlin := evalCheb3_lincomb2_eq_fast sin_ru [] sin_Tu_1 3936588805702081 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  simp only [chebT, evalCheb3List, mul_zero, add_zero, Int.cast_one, one_mul] at hlin ⊢
  rw [← hru] at hlin; push_cast at hlin; linarith

private theorem sin_p3_hTu2 (x y z : ℝ) :
    (31181719929966183601 : ℝ) * chebT 2 (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) = evalCheb3List sin_Tu_2 x y z := by
  have hru := sin_p3_hru x y z
  have hTu0 := sin_p3_hTu0 x y z
  have hTu1 := sin_p3_hTu1 x y z
  have hs := evalCheb3_mul_add_eq_fast sin_ru sin_Tu_1 sin_Tu_0 sin_Tu_2 2 (-63368) 63368 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  rw [← hru, ← hTu1, ← hTu0] at hs; rw [chebT_step]; simp only [Nat.reduceAdd]; push_cast at hs; linarith

private theorem sin_p3_hTu3 (x y z : ℝ) :
    (31181719929966183601 : ℝ) * chebT 3 (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) = evalCheb3List sin_Tu_3 x y z := by
  have hru := sin_p3_hru x y z
  have hTu1 := sin_p3_hTu1 x y z
  have hTu2 := sin_p3_hTu2 x y z
  have hs := evalCheb3_mul_add_eq_fast sin_ru sin_Tu_2 sin_Tu_1 sin_Tu_3 2 (-63368) 63368 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  rw [← hru, ← hTu2, ← hTu1] at hs; rw [chebT_step]; simp only [Nat.reduceAdd]; push_cast at hs; linarith

private theorem sin_p3_hTu4 (x y z : ℝ) :
    (31181719929966183601 : ℝ) * chebT 4 (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) = evalCheb3List sin_Tu_4 x y z := by
  have hru := sin_p3_hru x y z
  have hTu2 := sin_p3_hTu2 x y z
  have hTu3 := sin_p3_hTu3 x y z
  have hs := evalCheb3_mul_add_eq_fast sin_ru sin_Tu_3 sin_Tu_2 sin_Tu_4 2 (-63368) 63368 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  rw [← hru, ← hTu3, ← hTu2] at hs; rw [chebT_step]; simp only [Nat.reduceAdd]; push_cast at hs; linarith

private theorem sin_p3_hTu5 (x y z : ℝ) :
    (31181719929966183601 : ℝ) * chebT 5 (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) = evalCheb3List sin_Tu_5 x y z := by
  have hru := sin_p3_hru x y z
  have hTu3 := sin_p3_hTu3 x y z
  have hTu4 := sin_p3_hTu4 x y z
  have hs := evalCheb3_mul_add_eq_fast sin_ru sin_Tu_4 sin_Tu_3 sin_Tu_5 2 (-63368) 63368 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  rw [← hru, ← hTu4, ← hTu3] at hs; rw [chebT_step]; simp only [Nat.reduceAdd]; push_cast at hs; linarith

private theorem sin_p3_hTv0 (x y z : ℝ) :
    (31181719929966183601 : ℝ) * chebT 0 (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) = evalCheb3List sin_Tv_0 x y z := by
  simp only [chebT, sin_Tv_0, evalCheb3List]; push_cast; ring

private theorem sin_p3_hTv1 (x y z : ℝ) :
    (31181719929966183601 : ℝ) * chebT 1 (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) = evalCheb3List sin_Tv_1 x y z := by
  have hrv := sin_p3_hrv x y z
  have hlin := evalCheb3_lincomb2_eq_fast sin_rv [] sin_Tv_1 3936588805702081 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  simp only [chebT, evalCheb3List, mul_zero, add_zero, Int.cast_one, one_mul] at hlin ⊢
  rw [← hrv] at hlin; push_cast at hlin; linarith

private theorem sin_p3_hTv2 (x y z : ℝ) :
    (31181719929966183601 : ℝ) * chebT 2 (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) = evalCheb3List sin_Tv_2 x y z := by
  have hrv := sin_p3_hrv x y z
  have hTv0 := sin_p3_hTv0 x y z
  have hTv1 := sin_p3_hTv1 x y z
  have hs := evalCheb3_mul_add_eq_fast sin_rv sin_Tv_1 sin_Tv_0 sin_Tv_2 2 (-63368) 63368 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  rw [← hrv, ← hTv1, ← hTv0] at hs; rw [chebT_step]; simp only [Nat.reduceAdd]; push_cast at hs; linarith

private theorem sin_p3_hTv3 (x y z : ℝ) :
    (31181719929966183601 : ℝ) * chebT 3 (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) = evalCheb3List sin_Tv_3 x y z := by
  have hrv := sin_p3_hrv x y z
  have hTv1 := sin_p3_hTv1 x y z
  have hTv2 := sin_p3_hTv2 x y z
  have hs := evalCheb3_mul_add_eq_fast sin_rv sin_Tv_2 sin_Tv_1 sin_Tv_3 2 (-63368) 63368 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  rw [← hrv, ← hTv2, ← hTv1] at hs; rw [chebT_step]; simp only [Nat.reduceAdd]; push_cast at hs; linarith

private theorem sin_p3_hTv4 (x y z : ℝ) :
    (31181719929966183601 : ℝ) * chebT 4 (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) = evalCheb3List sin_Tv_4 x y z := by
  have hrv := sin_p3_hrv x y z
  have hTv2 := sin_p3_hTv2 x y z
  have hTv3 := sin_p3_hTv3 x y z
  have hs := evalCheb3_mul_add_eq_fast sin_rv sin_Tv_3 sin_Tv_2 sin_Tv_4 2 (-63368) 63368 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  rw [← hrv, ← hTv3, ← hTv2] at hs; rw [chebT_step]; simp only [Nat.reduceAdd]; push_cast at hs; linarith

private theorem sin_p3_hTv5 (x y z : ℝ) :
    (31181719929966183601 : ℝ) * chebT 5 (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) = evalCheb3List sin_Tv_5 x y z := by
  have hrv := sin_p3_hrv x y z
  have hTv3 := sin_p3_hTv3 x y z
  have hTv4 := sin_p3_hTv4 x y z
  have hs := evalCheb3_mul_add_eq_fast sin_rv sin_Tv_4 sin_Tv_3 sin_Tv_5 2 (-63368) 63368 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  rw [← hrv, ← hTv4, ← hTv3] at hs; rw [chebT_step]; simp only [Nat.reduceAdd]; push_cast at hs; linarith

private theorem sin_p3_hH0 (x y z : ℝ) :
    (1 : ℝ) * homChebU 0 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500)) = evalCheb3List sin_H_0 x y z := by
  simp only [homChebU, sin_H_0, evalCheb3List, chebT]; push_cast; ring

private theorem sin_p3_hH1 (x y z : ℝ) :
    (16222208 : ℝ) * homChebU 1 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500)) = evalCheb3List sin_H_1 x y z := by
  have htR := sin_p3_htR x y z
  have hlin := evalCheb3_lincomb2_eq_fast sin_tR [] sin_H_1 2 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  simp only [homChebU, evalCheb3List, mul_zero, add_zero] at hlin ⊢
  rw [← htR] at hlin; push_cast at hlin; linarith

private theorem sin_p3_hH2 (x y z : ℝ) :
    (2105280259162112 : ℝ) * homChebU 2 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500)) = evalCheb3List sin_H_2 x y z := by
  have htR := sin_p3_htR x y z
  have huvR := sin_p3_huvR x y z
  have hH0 := sin_p3_hH0 x y z
  have hH1 := sin_p3_hH1 x y z
  have hma := evalCheb3_mul_eq_fast sin_tR sin_H_1 sin_Ha_0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hmb := evalCheb3_mul_eq_fast sin_uvR sin_H_0 sin_Hb_0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hlc := evalCheb3_lincomb2_eq_fast sin_Ha_0 sin_Hb_0 sin_H_2 2 (-2097152) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  rw [← htR, ← hH1] at hma; rw [← huvR, ← hH0] at hmb
  rw [homChebU_step]; simp only [Nat.reduceAdd]; push_cast at hma hmb hlc; linarith

private theorem sin_p3_hH3 (x y z : ℝ) :
    (273218354099373492666368 : ℝ) * homChebU 3 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500)) = evalCheb3List sin_H_3 x y z := by
  have htR := sin_p3_htR x y z
  have huvR := sin_p3_huvR x y z
  have hH1 := sin_p3_hH1 x y z
  have hH2 := sin_p3_hH2 x y z
  have hma := evalCheb3_mul_eq_fast sin_tR sin_H_2 sin_Ha_1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hmb := evalCheb3_mul_eq_fast sin_uvR sin_H_1 sin_Hb_1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hlc := evalCheb3_lincomb2_eq_fast sin_Ha_1 sin_Hb_1 sin_H_3 2 (-16777216) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  rw [← htR, ← hH2] at hma; rw [← huvR, ← hH1] at hmb
  rw [homChebU_step]; simp only [Nat.reduceAdd]; push_cast at hma hmb hlc; linarith

private theorem sin_p3_hH4 (x y z : ℝ) :
    (35457639756941515741762370404352 : ℝ) * homChebU 4 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500)) = evalCheb3List sin_H_4 x y z := by
  have htR := sin_p3_htR x y z
  have huvR := sin_p3_huvR x y z
  have hH2 := sin_p3_hH2 x y z
  have hH3 := sin_p3_hH3 x y z
  have hma := evalCheb3_mul_eq_fast sin_tR sin_H_3 sin_Ha_2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hmb := evalCheb3_mul_eq_fast sin_uvR sin_H_2 sin_Hb_2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hlc := evalCheb3_lincomb2_eq_fast sin_Ha_2 sin_Hb_2 sin_H_4 2 (-16777216) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  rw [← htR, ← hH3] at hma; rw [← huvR, ← hH2] at hmb
  rw [homChebU_step]; simp only [Nat.reduceAdd]; push_cast at hma hmb hlc; linarith

private theorem sin_p3_hH5 (x y z : ℝ) :
    (4601609658609397697585147674179537993728 : ℝ) * homChebU 5 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500)) = evalCheb3List sin_H_5 x y z := by
  have htR := sin_p3_htR x y z
  have huvR := sin_p3_huvR x y z
  have hH3 := sin_p3_hH3 x y z
  have hH4 := sin_p3_hH4 x y z
  have hma := evalCheb3_mul_eq_fast sin_tR sin_H_4 sin_Ha_3 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hmb := evalCheb3_mul_eq_fast sin_uvR sin_H_3 sin_Hb_3 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hlc := evalCheb3_lincomb2_eq_fast sin_Ha_3 sin_Hb_3 sin_H_5 2 (-16777216) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  rw [← htR, ← hH4] at hma; rw [← huvR, ← hH3] at hmb
  rw [homChebU_step]; simp only [Nat.reduceAdd]; push_cast at hma hmb hlc; linarith

private theorem sin_p3_hH6 (x y z : ℝ) :
    (597186152134165121639578906250053557425266491392 : ℝ) * homChebU 6 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500)) = evalCheb3List sin_H_6 x y z := by
  have htR := sin_p3_htR x y z
  have huvR := sin_p3_huvR x y z
  have hH4 := sin_p3_hH4 x y z
  have hH5 := sin_p3_hH5 x y z
  have hma := evalCheb3_mul_eq_fast sin_tR sin_H_5 sin_Ha_4 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hmb := evalCheb3_mul_eq_fast sin_uvR sin_H_4 sin_Hb_4 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hlc := evalCheb3_lincomb2_eq_fast sin_Ha_4 sin_Hb_4 sin_H_6 2 (-16777216) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  rw [← htR, ← hH5] at hma; rw [← huvR, ← hH4] at hmb
  rw [homChebU_step]; simp only [Nat.reduceAdd]; push_cast at hma hmb hlc; linarith

private theorem sin_p3_hH7 (x y z : ℝ) :
    (77501423797120564076660400396806950557540939830329868288 : ℝ) * homChebU 7 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500)) = evalCheb3List sin_H_7 x y z := by
  have htR := sin_p3_htR x y z
  have huvR := sin_p3_huvR x y z
  have hH5 := sin_p3_hH5 x y z
  have hH6 := sin_p3_hH6 x y z
  have hma := evalCheb3_mul_eq_fast sin_tR sin_H_6 sin_Ha_5 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hmb := evalCheb3_mul_eq_fast sin_uvR sin_H_5 sin_Hb_5 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hlc := evalCheb3_lincomb2_eq_fast sin_Ha_5 sin_Hb_5 sin_H_7 2 (-16777216) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  rw [← htR, ← hH6] at hma; rw [← huvR, ← hH5] at hmb
  rw [homChebU_step]; simp only [Nat.reduceAdd]; push_cast at hma hmb hlc; linarith

private theorem sin_p3_hH8 (x y z : ℝ) :
    (10057953737064316732231303684802279102321160755544766655844319232 : ℝ) * homChebU 8 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500)) = evalCheb3List sin_H_8 x y z := by
  have htR := sin_p3_htR x y z
  have huvR := sin_p3_huvR x y z
  have hH6 := sin_p3_hH6 x y z
  have hH7 := sin_p3_hH7 x y z
  have hma := evalCheb3_mul_eq_fast sin_tR sin_H_7 sin_Ha_6 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hmb := evalCheb3_mul_eq_fast sin_uvR sin_H_6 sin_Hb_6 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hlc := evalCheb3_lincomb2_eq_fast sin_Ha_6 sin_Hb_6 sin_H_8 2 (-16777216) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  rw [← htR, ← hH7] at hma; rw [← huvR, ← hH6] at hmb
  rw [homChebU_step]; simp only [Nat.reduceAdd]; push_cast at hma hmb hlc; linarith

private theorem sin_p3_hH9 (x y z : ℝ) :
    (1305297740616277243265092099888232083775257220623074864020567697599234048 : ℝ) * homChebU 9 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500)) = evalCheb3List sin_H_9 x y z := by
  have htR := sin_p3_htR x y z
  have huvR := sin_p3_huvR x y z
  have hH7 := sin_p3_hH7 x y z
  have hH8 := sin_p3_hH8 x y z
  have hma := evalCheb3_mul_eq_fast sin_tR sin_H_8 sin_Ha_7 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hmb := evalCheb3_mul_eq_fast sin_uvR sin_H_7 sin_Hb_7 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hlc := evalCheb3_lincomb2_eq_fast sin_Ha_7 sin_Hb_7 sin_H_9 2 (-16777216) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  rw [← htR, ← hH8] at hma; rw [← huvR, ← hH7] at hmb
  rw [homChebU_step]; simp only [Nat.reduceAdd]; push_cast at hma hmb hlc; linarith

private theorem sin_p3_hH10 (x y z : ℝ) :
    (169398491601658381007303385468349420922205183091595280349706923748287002938703872 : ℝ) * homChebU 10 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500)) = evalCheb3List sin_H_10 x y z := by
  have htR := sin_p3_htR x y z
  have huvR := sin_p3_huvR x y z
  have hH8 := sin_p3_hH8 x y z
  have hH9 := sin_p3_hH9 x y z
  have hma := evalCheb3_mul_eq_fast sin_tR sin_H_9 sin_Ha_8 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hmb := evalCheb3_mul_eq_fast sin_uvR sin_H_8 sin_Hb_8 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hlc := evalCheb3_lincomb2_eq_fast sin_Ha_8 sin_Hb_8 sin_H_10 2 (-16777216) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  rw [← htR, ← hH9] at hma; rw [← huvR, ← hH8] at hmb
  rw [homChebU_step]; simp only [Nat.reduceAdd]; push_cast at hma hmb hlc; linarith

private theorem sin_p3_hH11 (x y z : ℝ) :
    (21984140525186843213149800305373933783036514390319533517210067648678811242946123695915008 : ℝ) * homChebU 11 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500)) = evalCheb3List sin_H_11 x y z := by
  have htR := sin_p3_htR x y z
  have huvR := sin_p3_huvR x y z
  have hH9 := sin_p3_hH9 x y z
  have hH10 := sin_p3_hH10 x y z
  have hma := evalCheb3_mul_eq_fast sin_tR sin_H_10 sin_Ha_9 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hmb := evalCheb3_mul_eq_fast sin_uvR sin_H_9 sin_Hb_9 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hlc := evalCheb3_lincomb2_eq_fast sin_Ha_9 sin_Hb_9 sin_H_11 2 (-16777216) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  rw [← htR, ← hH10] at hma; rw [← huvR, ← hH9] at hmb
  rw [homChebU_step]; simp only [Nat.reduceAdd]; push_cast at hma hmb hlc; linarith

private theorem sin_p3_hP0 (x y z : ℝ) :
    (5048468458701919943311911388288421062296783420193054686477986685880631296 : ℝ) * ((∑ a ∈ Finset.range 6, ∑ b ∈ Finset.range 6,
    chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
      ((((A_Q 0).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
    homChebU 0 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500))) =
    evalCheb3List sin_P_0 x y z := by
  have hTu0 := sin_p3_hTu0 x y z
  have hTu1 := sin_p3_hTu1 x y z
  have hTu2 := sin_p3_hTu2 x y z
  have hTu3 := sin_p3_hTu3 x y z
  have hTu4 := sin_p3_hTu4 x y z
  have hTu5 := sin_p3_hTu5 x y z
  have hTv0 := sin_p3_hTv0 x y z
  have hTv1 := sin_p3_hTv1 x y z
  have hTv2 := sin_p3_hTv2 x y z
  have hTv3 := sin_p3_hTv3 x y z
  have hTv4 := sin_p3_hTv4 x y z
  have hTv5 := sin_p3_hTv5 x y z
  have hH0 := sin_p3_hH0 x y z
  have hB := eval_band_compress_3d_fast (A_Q 0) [sin_Tu_0, sin_Tu_1, sin_Tu_2, sin_Tu_3, sin_Tu_4, sin_Tu_5] [sin_Tv_0, sin_Tv_1, sin_Tv_2, sin_Tv_3, sin_Tv_4, sin_Tv_5] sin_B_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hM := evalCheb3_mul_eq_fast sin_B_0 sin_H_0 sin_P_0 64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hBeq : (∑ i ∈ Finset.range 6, ∑ j ∈ Finset.range 6,
      evalCheb3List ([sin_Tu_0, sin_Tu_1, sin_Tu_2, sin_Tu_3, sin_Tu_4, sin_Tu_5].getD i []) x y z * evalCheb3List ([sin_Tv_0, sin_Tv_1, sin_Tv_2, sin_Tv_3, sin_Tv_4, sin_Tv_5].getD j []) x y z *
        (((A_Q 0).getD i []).getD j 0 : ℝ)) =
      (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * ∑ a ∈ Finset.range 6, ∑ b ∈ Finset.range 6,
        chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
          ((((A_Q 0).getD a []).getD b 0 : ℝ) / D_A ^ 2) := by
    have hDAne : D_A ^ 2 ≠ 0 := by have := hDA_pos; positivity
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a ha
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b hb
    have ha' : a < 6 := Finset.mem_range.mp ha; have hb' : b < 6 := Finset.mem_range.mp hb
    have hgx : evalCheb3List ([sin_Tu_0, sin_Tu_1, sin_Tu_2, sin_Tu_3, sin_Tu_4, sin_Tu_5].getD a []) x y z = (31181719929966183601 : ℝ) * chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) := by
      interval_cases a
      · exact hTu0.symm
      · exact hTu1.symm
      · exact hTu2.symm
      · exact hTu3.symm
      · exact hTu4.symm
      · exact hTu5.symm
    have hgy : evalCheb3List ([sin_Tv_0, sin_Tv_1, sin_Tv_2, sin_Tv_3, sin_Tv_4, sin_Tv_5].getD b []) x y z = (31181719929966183601 : ℝ) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) := by
      interval_cases b
      · exact hTv0.symm
      · exact hTv1.symm
      · exact hTv2.symm
      · exact hTv3.symm
      · exact hTv4.symm
      · exact hTv5.symm
    rw [hgx, hgy]
    have hmul : ∀ c1 c2 q : ℝ, (31181719929966183601 : ℝ) * c1 * ((31181719929966183601 : ℝ) * c2) * q =
        (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * (c1 * c2 * (q / D_A ^ 2)) := by
      intro c1 c2 q; rw [show (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * (c1 * c2 * (q / D_A ^ 2)) =
        (31181719929966183601 : ℝ) * c1 * ((31181719929966183601 : ℝ) * c2) * (D_A ^ 2 * (q / D_A ^ 2)) by ring, mul_div_cancel₀ q hDAne]
    exact hmul _ _ _
  erw [hBeq] at hB; rw [← hB, ← hH0] at hM; unfold D_A D_A_int at hM ⊢; push_cast at hM ⊢; linarith

private theorem sin_p3_hP1 (x y z : ℝ) :
    (327589221674007821279016141673534121856637513493292533117682749758345056220086272 : ℝ) * ((∑ a ∈ Finset.range 6, ∑ b ∈ Finset.range 6,
    chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
      ((((A_Q 1).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
    homChebU 1 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500))) =
    evalCheb3List sin_P_1 x y z := by
  have hTu0 := sin_p3_hTu0 x y z
  have hTu1 := sin_p3_hTu1 x y z
  have hTu2 := sin_p3_hTu2 x y z
  have hTu3 := sin_p3_hTu3 x y z
  have hTu4 := sin_p3_hTu4 x y z
  have hTu5 := sin_p3_hTu5 x y z
  have hTv0 := sin_p3_hTv0 x y z
  have hTv1 := sin_p3_hTv1 x y z
  have hTv2 := sin_p3_hTv2 x y z
  have hTv3 := sin_p3_hTv3 x y z
  have hTv4 := sin_p3_hTv4 x y z
  have hTv5 := sin_p3_hTv5 x y z
  have hH1 := sin_p3_hH1 x y z
  have hB := eval_band_compress_3d_fast (A_Q 1) [sin_Tu_0, sin_Tu_1, sin_Tu_2, sin_Tu_3, sin_Tu_4, sin_Tu_5] [sin_Tv_0, sin_Tv_1, sin_Tv_2, sin_Tv_3, sin_Tv_4, sin_Tv_5] sin_B_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hM := evalCheb3_mul_eq_fast sin_B_1 sin_H_1 sin_P_1 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hBeq : (∑ i ∈ Finset.range 6, ∑ j ∈ Finset.range 6,
      evalCheb3List ([sin_Tu_0, sin_Tu_1, sin_Tu_2, sin_Tu_3, sin_Tu_4, sin_Tu_5].getD i []) x y z * evalCheb3List ([sin_Tv_0, sin_Tv_1, sin_Tv_2, sin_Tv_3, sin_Tv_4, sin_Tv_5].getD j []) x y z *
        (((A_Q 1).getD i []).getD j 0 : ℝ)) =
      (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * ∑ a ∈ Finset.range 6, ∑ b ∈ Finset.range 6,
        chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
          ((((A_Q 1).getD a []).getD b 0 : ℝ) / D_A ^ 2) := by
    have hDAne : D_A ^ 2 ≠ 0 := by have := hDA_pos; positivity
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a ha
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b hb
    have ha' : a < 6 := Finset.mem_range.mp ha; have hb' : b < 6 := Finset.mem_range.mp hb
    have hgx : evalCheb3List ([sin_Tu_0, sin_Tu_1, sin_Tu_2, sin_Tu_3, sin_Tu_4, sin_Tu_5].getD a []) x y z = (31181719929966183601 : ℝ) * chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) := by
      interval_cases a
      · exact hTu0.symm
      · exact hTu1.symm
      · exact hTu2.symm
      · exact hTu3.symm
      · exact hTu4.symm
      · exact hTu5.symm
    have hgy : evalCheb3List ([sin_Tv_0, sin_Tv_1, sin_Tv_2, sin_Tv_3, sin_Tv_4, sin_Tv_5].getD b []) x y z = (31181719929966183601 : ℝ) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) := by
      interval_cases b
      · exact hTv0.symm
      · exact hTv1.symm
      · exact hTv2.symm
      · exact hTv3.symm
      · exact hTv4.symm
      · exact hTv5.symm
    rw [hgx, hgy]
    have hmul : ∀ c1 c2 q : ℝ, (31181719929966183601 : ℝ) * c1 * ((31181719929966183601 : ℝ) * c2) * q =
        (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * (c1 * c2 * (q / D_A ^ 2)) := by
      intro c1 c2 q; rw [show (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * (c1 * c2 * (q / D_A ^ 2)) =
        (31181719929966183601 : ℝ) * c1 * ((31181719929966183601 : ℝ) * c2) * (D_A ^ 2 * (q / D_A ^ 2)) by ring, mul_div_cancel₀ q hDAne]
    exact hmul _ _ _
  erw [hBeq] at hB; rw [← hB, ← hH1] at hM; unfold D_A D_A_int at hM ⊢; push_cast at hM ⊢; linarith

private theorem sin_p3_hP2 (x y z : ℝ) :
    (677593966406633524029213541873397683688820732366381121398827694993148011754815488 : ℝ) * ((∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range 5,
    chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
      ((((A_Q 2).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
    homChebU 2 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500))) =
    evalCheb3List sin_P_2 x y z := by
  have hTu0 := sin_p3_hTu0 x y z
  have hTu1 := sin_p3_hTu1 x y z
  have hTu2 := sin_p3_hTu2 x y z
  have hTu3 := sin_p3_hTu3 x y z
  have hTu4 := sin_p3_hTu4 x y z
  have hTv0 := sin_p3_hTv0 x y z
  have hTv1 := sin_p3_hTv1 x y z
  have hTv2 := sin_p3_hTv2 x y z
  have hTv3 := sin_p3_hTv3 x y z
  have hTv4 := sin_p3_hTv4 x y z
  have hH2 := sin_p3_hH2 x y z
  have hB := eval_band_compress_3d_fast (A_Q 2) [sin_Tu_0, sin_Tu_1, sin_Tu_2, sin_Tu_3, sin_Tu_4] [sin_Tv_0, sin_Tv_1, sin_Tv_2, sin_Tv_3, sin_Tv_4] sin_B_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hM := evalCheb3_mul_eq_fast sin_B_2 sin_H_2 sin_P_2 1003875856 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hBeq : (∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
      evalCheb3List ([sin_Tu_0, sin_Tu_1, sin_Tu_2, sin_Tu_3, sin_Tu_4].getD i []) x y z * evalCheb3List ([sin_Tv_0, sin_Tv_1, sin_Tv_2, sin_Tv_3, sin_Tv_4].getD j []) x y z *
        (((A_Q 2).getD i []).getD j 0 : ℝ)) =
      (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * ∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range 5,
        chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
          ((((A_Q 2).getD a []).getD b 0 : ℝ) / D_A ^ 2) := by
    have hDAne : D_A ^ 2 ≠ 0 := by have := hDA_pos; positivity
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a ha
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b hb
    have ha' : a < 5 := Finset.mem_range.mp ha; have hb' : b < 5 := Finset.mem_range.mp hb
    have hgx : evalCheb3List ([sin_Tu_0, sin_Tu_1, sin_Tu_2, sin_Tu_3, sin_Tu_4].getD a []) x y z = (31181719929966183601 : ℝ) * chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) := by
      interval_cases a
      · exact hTu0.symm
      · exact hTu1.symm
      · exact hTu2.symm
      · exact hTu3.symm
      · exact hTu4.symm
    have hgy : evalCheb3List ([sin_Tv_0, sin_Tv_1, sin_Tv_2, sin_Tv_3, sin_Tv_4].getD b []) x y z = (31181719929966183601 : ℝ) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) := by
      interval_cases b
      · exact hTv0.symm
      · exact hTv1.symm
      · exact hTv2.symm
      · exact hTv3.symm
      · exact hTv4.symm
    rw [hgx, hgy]
    have hmul : ∀ c1 c2 q : ℝ, (31181719929966183601 : ℝ) * c1 * ((31181719929966183601 : ℝ) * c2) * q =
        (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * (c1 * c2 * (q / D_A ^ 2)) := by
      intro c1 c2 q; rw [show (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * (c1 * c2 * (q / D_A ^ 2)) =
        (31181719929966183601 : ℝ) * c1 * ((31181719929966183601 : ℝ) * c2) * (D_A ^ 2 * (q / D_A ^ 2)) by ring, mul_div_cancel₀ q hDAne]
    exact hmul _ _ _
  erw [hBeq] at hB; rw [← hB, ← hH2] at hM; unfold D_A D_A_int at hM ⊢; push_cast at hM ⊢; linarith

private theorem sin_p3_hP3 (x y z : ℝ) :
    (87936562100747372852599201221495735132146057561278134068840270594715244971784494783660032 : ℝ) * ((∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range 5,
    chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
      ((((A_Q 3).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
    homChebU 3 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500))) =
    evalCheb3List sin_P_3 x y z := by
  have hTu0 := sin_p3_hTu0 x y z
  have hTu1 := sin_p3_hTu1 x y z
  have hTu2 := sin_p3_hTu2 x y z
  have hTu3 := sin_p3_hTu3 x y z
  have hTu4 := sin_p3_hTu4 x y z
  have hTv0 := sin_p3_hTv0 x y z
  have hTv1 := sin_p3_hTv1 x y z
  have hTv2 := sin_p3_hTv2 x y z
  have hTv3 := sin_p3_hTv3 x y z
  have hTv4 := sin_p3_hTv4 x y z
  have hH3 := sin_p3_hH3 x y z
  have hB := eval_band_compress_3d_fast (A_Q 3) [sin_Tu_0, sin_Tu_1, sin_Tu_2, sin_Tu_3, sin_Tu_4] [sin_Tv_0, sin_Tv_1, sin_Tv_2, sin_Tv_3, sin_Tv_4] sin_B_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hM := evalCheb3_mul_eq_fast sin_B_3 sin_H_3 sin_P_3 1003875856 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hBeq : (∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
      evalCheb3List ([sin_Tu_0, sin_Tu_1, sin_Tu_2, sin_Tu_3, sin_Tu_4].getD i []) x y z * evalCheb3List ([sin_Tv_0, sin_Tv_1, sin_Tv_2, sin_Tv_3, sin_Tv_4].getD j []) x y z *
        (((A_Q 3).getD i []).getD j 0 : ℝ)) =
      (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * ∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range 5,
        chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
          ((((A_Q 3).getD a []).getD b 0 : ℝ) / D_A ^ 2) := by
    have hDAne : D_A ^ 2 ≠ 0 := by have := hDA_pos; positivity
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a ha
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b hb
    have ha' : a < 5 := Finset.mem_range.mp ha; have hb' : b < 5 := Finset.mem_range.mp hb
    have hgx : evalCheb3List ([sin_Tu_0, sin_Tu_1, sin_Tu_2, sin_Tu_3, sin_Tu_4].getD a []) x y z = (31181719929966183601 : ℝ) * chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) := by
      interval_cases a
      · exact hTu0.symm
      · exact hTu1.symm
      · exact hTu2.symm
      · exact hTu3.symm
      · exact hTu4.symm
    have hgy : evalCheb3List ([sin_Tv_0, sin_Tv_1, sin_Tv_2, sin_Tv_3, sin_Tv_4].getD b []) x y z = (31181719929966183601 : ℝ) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) := by
      interval_cases b
      · exact hTv0.symm
      · exact hTv1.symm
      · exact hTv2.symm
      · exact hTv3.symm
      · exact hTv4.symm
    rw [hgx, hgy]
    have hmul : ∀ c1 c2 q : ℝ, (31181719929966183601 : ℝ) * c1 * ((31181719929966183601 : ℝ) * c2) * q =
        (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * (c1 * c2 * (q / D_A ^ 2)) := by
      intro c1 c2 q; rw [show (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * (c1 * c2 * (q / D_A ^ 2)) =
        (31181719929966183601 : ℝ) * c1 * ((31181719929966183601 : ℝ) * c2) * (D_A ^ 2 * (q / D_A ^ 2)) by ring, mul_div_cancel₀ q hDAne]
    exact hmul _ _ _
  erw [hBeq] at hB; rw [← hB, ← hH3] at hM; unfold D_A D_A_int at hM ⊢; push_cast at hM ⊢; linarith

private theorem sin_p3_hP4 (x y z : ℝ) :
    (181890245355213351447668894434160601490352355395023475392485670170914603410897255717142528 : ℝ) * ((∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 4,
    chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
      ((((A_Q 4).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
    homChebU 4 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500))) =
    evalCheb3List sin_P_4 x y z := by
  have hTu0 := sin_p3_hTu0 x y z
  have hTu1 := sin_p3_hTu1 x y z
  have hTu2 := sin_p3_hTu2 x y z
  have hTu3 := sin_p3_hTu3 x y z
  have hTv0 := sin_p3_hTv0 x y z
  have hTv1 := sin_p3_hTv1 x y z
  have hTv2 := sin_p3_hTv2 x y z
  have hTv3 := sin_p3_hTv3 x y z
  have hH4 := sin_p3_hH4 x y z
  have hB := eval_band_compress_3d_fast (A_Q 4) [sin_Tu_0, sin_Tu_1, sin_Tu_2, sin_Tu_3] [sin_Tv_0, sin_Tv_1, sin_Tv_2, sin_Tv_3] sin_B_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hM := evalCheb3_mul_eq_fast sin_B_4 sin_H_4 sin_P_4 62985420891233296 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hBeq : (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 4,
      evalCheb3List ([sin_Tu_0, sin_Tu_1, sin_Tu_2, sin_Tu_3].getD i []) x y z * evalCheb3List ([sin_Tv_0, sin_Tv_1, sin_Tv_2, sin_Tv_3].getD j []) x y z *
        (((A_Q 4).getD i []).getD j 0 : ℝ)) =
      (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * ∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 4,
        chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
          ((((A_Q 4).getD a []).getD b 0 : ℝ) / D_A ^ 2) := by
    have hDAne : D_A ^ 2 ≠ 0 := by have := hDA_pos; positivity
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a ha
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b hb
    have ha' : a < 4 := Finset.mem_range.mp ha; have hb' : b < 4 := Finset.mem_range.mp hb
    have hgx : evalCheb3List ([sin_Tu_0, sin_Tu_1, sin_Tu_2, sin_Tu_3].getD a []) x y z = (31181719929966183601 : ℝ) * chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) := by
      interval_cases a
      · exact hTu0.symm
      · exact hTu1.symm
      · exact hTu2.symm
      · exact hTu3.symm
    have hgy : evalCheb3List ([sin_Tv_0, sin_Tv_1, sin_Tv_2, sin_Tv_3].getD b []) x y z = (31181719929966183601 : ℝ) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) := by
      interval_cases b
      · exact hTv0.symm
      · exact hTv1.symm
      · exact hTv2.symm
      · exact hTv3.symm
    rw [hgx, hgy]
    have hmul : ∀ c1 c2 q : ℝ, (31181719929966183601 : ℝ) * c1 * ((31181719929966183601 : ℝ) * c2) * q =
        (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * (c1 * c2 * (q / D_A ^ 2)) := by
      intro c1 c2 q; rw [show (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * (c1 * c2 * (q / D_A ^ 2)) =
        (31181719929966183601 : ℝ) * c1 * ((31181719929966183601 : ℝ) * c2) * (D_A ^ 2 * (q / D_A ^ 2)) by ring, mul_div_cancel₀ q hDAne]
    exact hmul _ _ _
  erw [hBeq] at hB; rw [← hB, ← hH4] at hM; unfold D_A D_A_int at hM ⊢; push_cast at hM ⊢; linarith

private theorem sin_p3_hP5 (x y z : ℝ) :
    (23605291146586438972489487365127964662252847220063943861598273428255777974152677990981402038894592 : ℝ) * ((∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 4,
    chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
      ((((A_Q 5).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
    homChebU 5 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500))) =
    evalCheb3List sin_P_5 x y z := by
  have hTu0 := sin_p3_hTu0 x y z
  have hTu1 := sin_p3_hTu1 x y z
  have hTu2 := sin_p3_hTu2 x y z
  have hTu3 := sin_p3_hTu3 x y z
  have hTv0 := sin_p3_hTv0 x y z
  have hTv1 := sin_p3_hTv1 x y z
  have hTv2 := sin_p3_hTv2 x y z
  have hTv3 := sin_p3_hTv3 x y z
  have hH5 := sin_p3_hH5 x y z
  have hB := eval_band_compress_3d_fast (A_Q 5) [sin_Tu_0, sin_Tu_1, sin_Tu_2, sin_Tu_3] [sin_Tv_0, sin_Tv_1, sin_Tv_2, sin_Tv_3] sin_B_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hM := evalCheb3_mul_eq_fast sin_B_5 sin_H_5 sin_P_5 62985420891233296 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hBeq : (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 4,
      evalCheb3List ([sin_Tu_0, sin_Tu_1, sin_Tu_2, sin_Tu_3].getD i []) x y z * evalCheb3List ([sin_Tv_0, sin_Tv_1, sin_Tv_2, sin_Tv_3].getD j []) x y z *
        (((A_Q 5).getD i []).getD j 0 : ℝ)) =
      (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * ∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 4,
        chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
          ((((A_Q 5).getD a []).getD b 0 : ℝ) / D_A ^ 2) := by
    have hDAne : D_A ^ 2 ≠ 0 := by have := hDA_pos; positivity
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a ha
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b hb
    have ha' : a < 4 := Finset.mem_range.mp ha; have hb' : b < 4 := Finset.mem_range.mp hb
    have hgx : evalCheb3List ([sin_Tu_0, sin_Tu_1, sin_Tu_2, sin_Tu_3].getD a []) x y z = (31181719929966183601 : ℝ) * chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) := by
      interval_cases a
      · exact hTu0.symm
      · exact hTu1.symm
      · exact hTu2.symm
      · exact hTu3.symm
    have hgy : evalCheb3List ([sin_Tv_0, sin_Tv_1, sin_Tv_2, sin_Tv_3].getD b []) x y z = (31181719929966183601 : ℝ) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) := by
      interval_cases b
      · exact hTv0.symm
      · exact hTv1.symm
      · exact hTv2.symm
      · exact hTv3.symm
    rw [hgx, hgy]
    have hmul : ∀ c1 c2 q : ℝ, (31181719929966183601 : ℝ) * c1 * ((31181719929966183601 : ℝ) * c2) * q =
        (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * (c1 * c2 * (q / D_A ^ 2)) := by
      intro c1 c2 q; rw [show (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * (c1 * c2 * (q / D_A ^ 2)) =
        (31181719929966183601 : ℝ) * c1 * ((31181719929966183601 : ℝ) * c2) * (D_A ^ 2 * (q / D_A ^ 2)) by ring, mul_div_cancel₀ q hDAne]
    exact hmul _ _ _
  erw [hBeq] at hB; rw [← hB, ← hH5] at hM; unfold D_A D_A_int at hM ⊢; push_cast at hM ⊢; linarith

private theorem sin_p3_hP6 (x y z : ℝ) :
    (48825790953878577973143259814449763038297014121137186747686669845795059503663360207579761520672768 : ℝ) * ((∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3,
    chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
      ((((A_Q 6).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
    homChebU 6 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500))) =
    evalCheb3List sin_P_6 x y z := by
  have hTu0 := sin_p3_hTu0 x y z
  have hTu1 := sin_p3_hTu1 x y z
  have hTu2 := sin_p3_hTu2 x y z
  have hTv0 := sin_p3_hTv0 x y z
  have hTv1 := sin_p3_hTv1 x y z
  have hTv2 := sin_p3_hTv2 x y z
  have hH6 := sin_p3_hH6 x y z
  have hB := eval_band_compress_3d_fast (A_Q 6) [sin_Tu_0, sin_Tu_1, sin_Tu_2] [sin_Tv_0, sin_Tv_1, sin_Tv_2] sin_B_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hM := evalCheb3_mul_eq_fast sin_B_6 sin_H_6 sin_P_6 3951846457044194244856336 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hBeq : (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
      evalCheb3List ([sin_Tu_0, sin_Tu_1, sin_Tu_2].getD i []) x y z * evalCheb3List ([sin_Tv_0, sin_Tv_1, sin_Tv_2].getD j []) x y z *
        (((A_Q 6).getD i []).getD j 0 : ℝ)) =
      (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3,
        chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
          ((((A_Q 6).getD a []).getD b 0 : ℝ) / D_A ^ 2) := by
    have hDAne : D_A ^ 2 ≠ 0 := by have := hDA_pos; positivity
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a ha
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b hb
    have ha' : a < 3 := Finset.mem_range.mp ha; have hb' : b < 3 := Finset.mem_range.mp hb
    have hgx : evalCheb3List ([sin_Tu_0, sin_Tu_1, sin_Tu_2].getD a []) x y z = (31181719929966183601 : ℝ) * chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) := by
      interval_cases a
      · exact hTu0.symm
      · exact hTu1.symm
      · exact hTu2.symm
    have hgy : evalCheb3List ([sin_Tv_0, sin_Tv_1, sin_Tv_2].getD b []) x y z = (31181719929966183601 : ℝ) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) := by
      interval_cases b
      · exact hTv0.symm
      · exact hTv1.symm
      · exact hTv2.symm
    rw [hgx, hgy]
    have hmul : ∀ c1 c2 q : ℝ, (31181719929966183601 : ℝ) * c1 * ((31181719929966183601 : ℝ) * c2) * q =
        (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * (c1 * c2 * (q / D_A ^ 2)) := by
      intro c1 c2 q; rw [show (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * (c1 * c2 * (q / D_A ^ 2)) =
        (31181719929966183601 : ℝ) * c1 * ((31181719929966183601 : ℝ) * c2) * (D_A ^ 2 * (q / D_A ^ 2)) by ring, mul_div_cancel₀ q hDAne]
    exact hmul _ _ _
  erw [hBeq] at hB; rw [← hB, ← hH6] at hM; unfold D_A D_A_int at hM ⊢; push_cast at hM ⊢; linarith

private theorem sin_p3_hP7 (x y z : ℝ) :
    (6336497092946693588996386996064363692463729030816197119646533416526523045126430330130256543829999539453952 : ℝ) * ((∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3,
    chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
      ((((A_Q 7).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
    homChebU 7 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500))) =
    evalCheb3List sin_P_7 x y z := by
  have hTu0 := sin_p3_hTu0 x y z
  have hTu1 := sin_p3_hTu1 x y z
  have hTu2 := sin_p3_hTu2 x y z
  have hTv0 := sin_p3_hTv0 x y z
  have hTv1 := sin_p3_hTv1 x y z
  have hTv2 := sin_p3_hTv2 x y z
  have hH7 := sin_p3_hH7 x y z
  have hB := eval_band_compress_3d_fast (A_Q 7) [sin_Tu_0, sin_Tu_1, sin_Tu_2] [sin_Tv_0, sin_Tv_1, sin_Tv_2] sin_B_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hM := evalCheb3_mul_eq_fast sin_B_7 sin_H_7 sin_P_7 3951846457044194244856336 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hBeq : (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
      evalCheb3List ([sin_Tu_0, sin_Tu_1, sin_Tu_2].getD i []) x y z * evalCheb3List ([sin_Tv_0, sin_Tv_1, sin_Tv_2].getD j []) x y z *
        (((A_Q 7).getD i []).getD j 0 : ℝ)) =
      (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3,
        chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
          ((((A_Q 7).getD a []).getD b 0 : ℝ) / D_A ^ 2) := by
    have hDAne : D_A ^ 2 ≠ 0 := by have := hDA_pos; positivity
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a ha
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b hb
    have ha' : a < 3 := Finset.mem_range.mp ha; have hb' : b < 3 := Finset.mem_range.mp hb
    have hgx : evalCheb3List ([sin_Tu_0, sin_Tu_1, sin_Tu_2].getD a []) x y z = (31181719929966183601 : ℝ) * chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) := by
      interval_cases a
      · exact hTu0.symm
      · exact hTu1.symm
      · exact hTu2.symm
    have hgy : evalCheb3List ([sin_Tv_0, sin_Tv_1, sin_Tv_2].getD b []) x y z = (31181719929966183601 : ℝ) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) := by
      interval_cases b
      · exact hTv0.symm
      · exact hTv1.symm
      · exact hTv2.symm
    rw [hgx, hgy]
    have hmul : ∀ c1 c2 q : ℝ, (31181719929966183601 : ℝ) * c1 * ((31181719929966183601 : ℝ) * c2) * q =
        (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * (c1 * c2 * (q / D_A ^ 2)) := by
      intro c1 c2 q; rw [show (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * (c1 * c2 * (q / D_A ^ 2)) =
        (31181719929966183601 : ℝ) * c1 * ((31181719929966183601 : ℝ) * c2) * (D_A ^ 2 * (q / D_A ^ 2)) by ring, mul_div_cancel₀ q hDAne]
    exact hmul _ _ _
  erw [hBeq] at hB; rw [← hB, ← hH7] at hM; unfold D_A D_A_int at hM ⊢; push_cast at hM ⊢; linarith

private theorem sin_p3_hP8 (x y z : ℝ) :
    (3276643364816267761713066675404574382569301112261474990793107041294361620103251941953481985043261976215552 : ℝ) * ((∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2,
    chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
      ((((A_Q 8).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
    homChebU 8 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500))) =
    evalCheb3List sin_P_8 x y z := by
  have hTu0 := sin_p3_hTu0 x y z
  have hTu1 := sin_p3_hTu1 x y z
  have hTv0 := sin_p3_hTv0 x y z
  have hTv1 := sin_p3_hTv1 x y z
  have hH8 := sin_p3_hH8 x y z
  have hB := eval_band_compress_3d_fast (A_Q 8) [sin_Tu_0, sin_Tu_1] [sin_Tv_0, sin_Tv_1] sin_B_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hM := evalCheb3_mul_eq_fast sin_B_8 sin_H_8 sin_P_8 991790811211451931846356974755904 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hBeq : (∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2,
      evalCheb3List ([sin_Tu_0, sin_Tu_1].getD i []) x y z * evalCheb3List ([sin_Tv_0, sin_Tv_1].getD j []) x y z *
        (((A_Q 8).getD i []).getD j 0 : ℝ)) =
      (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2,
        chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
          ((((A_Q 8).getD a []).getD b 0 : ℝ) / D_A ^ 2) := by
    have hDAne : D_A ^ 2 ≠ 0 := by have := hDA_pos; positivity
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a ha
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b hb
    have ha' : a < 2 := Finset.mem_range.mp ha; have hb' : b < 2 := Finset.mem_range.mp hb
    have hgx : evalCheb3List ([sin_Tu_0, sin_Tu_1].getD a []) x y z = (31181719929966183601 : ℝ) * chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) := by
      interval_cases a
      · exact hTu0.symm
      · exact hTu1.symm
    have hgy : evalCheb3List ([sin_Tv_0, sin_Tv_1].getD b []) x y z = (31181719929966183601 : ℝ) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) := by
      interval_cases b
      · exact hTv0.symm
      · exact hTv1.symm
    rw [hgx, hgy]
    have hmul : ∀ c1 c2 q : ℝ, (31181719929966183601 : ℝ) * c1 * ((31181719929966183601 : ℝ) * c2) * q =
        (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * (c1 * c2 * (q / D_A ^ 2)) := by
      intro c1 c2 q; rw [show (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * (c1 * c2 * (q / D_A ^ 2)) =
        (31181719929966183601 : ℝ) * c1 * ((31181719929966183601 : ℝ) * c2) * (D_A ^ 2 * (q / D_A ^ 2)) by ring, mul_div_cancel₀ q hDAne]
    exact hmul _ _ _
  erw [hBeq] at hB; rw [← hB, ← hH8] at hM; unfold D_A D_A_int at hM ⊢; push_cast at hM ⊢; linarith

private theorem sin_p3_hP9 (x y z : ℝ) :
    (106308780411738754828407607852562979571021554115473995374887734780283446857063868957546622171249369553319474757632 : ℝ) * ((∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2,
    chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
      ((((A_Q 9).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
    homChebU 9 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500))) =
    evalCheb3List sin_P_9 x y z := by
  have hTu0 := sin_p3_hTu0 x y z
  have hTu1 := sin_p3_hTu1 x y z
  have hTv0 := sin_p3_hTv0 x y z
  have hTv1 := sin_p3_hTv1 x y z
  have hH9 := sin_p3_hH9 x y z
  have hB := eval_band_compress_3d_fast (A_Q 9) [sin_Tu_0, sin_Tu_1] [sin_Tv_0, sin_Tv_1] sin_B_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hM := evalCheb3_mul_eq_fast sin_B_9 sin_H_9 sin_P_9 3967163244845807727385427899023616 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hBeq : (∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2,
      evalCheb3List ([sin_Tu_0, sin_Tu_1].getD i []) x y z * evalCheb3List ([sin_Tv_0, sin_Tv_1].getD j []) x y z *
        (((A_Q 9).getD i []).getD j 0 : ℝ)) =
      (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2,
        chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
          ((((A_Q 9).getD a []).getD b 0 : ℝ) / D_A ^ 2) := by
    have hDAne : D_A ^ 2 ≠ 0 := by have := hDA_pos; positivity
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a ha
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b hb
    have ha' : a < 2 := Finset.mem_range.mp ha; have hb' : b < 2 := Finset.mem_range.mp hb
    have hgx : evalCheb3List ([sin_Tu_0, sin_Tu_1].getD a []) x y z = (31181719929966183601 : ℝ) * chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) := by
      interval_cases a
      · exact hTu0.symm
      · exact hTu1.symm
    have hgy : evalCheb3List ([sin_Tv_0, sin_Tv_1].getD b []) x y z = (31181719929966183601 : ℝ) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) := by
      interval_cases b
      · exact hTv0.symm
      · exact hTv1.symm
    rw [hgx, hgy]
    have hmul : ∀ c1 c2 q : ℝ, (31181719929966183601 : ℝ) * c1 * ((31181719929966183601 : ℝ) * c2) * q =
        (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * (c1 * c2 * (q / D_A ^ 2)) := by
      intro c1 c2 q; rw [show (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * (c1 * c2 * (q / D_A ^ 2)) =
        (31181719929966183601 : ℝ) * c1 * ((31181719929966183601 : ℝ) * c2) * (D_A ^ 2 * (q / D_A ^ 2)) by ring, mul_div_cancel₀ q hDAne]
    exact hmul _ _ _
  erw [hBeq] at hB; rw [← hB, ← hH9] at hM; unfold D_A D_A_int at hM ⊢; push_cast at hM ⊢; linarith

private theorem sin_p3_hP10 (x y z : ℝ) :
    (879567255783829192833546394170630908870908795671216230386143490286662791721315202121168467442873208312882855411712 : ℝ) * ((∑ a ∈ Finset.range 1, ∑ b ∈ Finset.range 1,
    chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
      ((((A_Q 10).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
    homChebU 10 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500))) =
    evalCheb3List sin_P_10 x y z := by
  have hTu0 := sin_p3_hTu0 x y z
  have hTv0 := sin_p3_hTv0 x y z
  have hH10 := sin_p3_hH10 x y z
  have hB := eval_band_compress_3d_fast (A_Q 10) [sin_Tu_0] [sin_Tv_0] sin_B_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hM := evalCheb3_mul_eq_fast sin_B_10 sin_H_10 sin_P_10 62227178098614419067819704282165844940864 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hBeq : (∑ i ∈ Finset.range 1, ∑ j ∈ Finset.range 1,
      evalCheb3List ([sin_Tu_0].getD i []) x y z * evalCheb3List ([sin_Tv_0].getD j []) x y z *
        (((A_Q 10).getD i []).getD j 0 : ℝ)) =
      (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * ∑ a ∈ Finset.range 1, ∑ b ∈ Finset.range 1,
        chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
          ((((A_Q 10).getD a []).getD b 0 : ℝ) / D_A ^ 2) := by
    have hDAne : D_A ^ 2 ≠ 0 := by have := hDA_pos; positivity
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a ha
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b hb
    have ha' : a < 1 := Finset.mem_range.mp ha; have hb' : b < 1 := Finset.mem_range.mp hb
    have hgx : evalCheb3List ([sin_Tu_0].getD a []) x y z = (31181719929966183601 : ℝ) * chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) := by
      interval_cases a
      · exact hTu0.symm
    have hgy : evalCheb3List ([sin_Tv_0].getD b []) x y z = (31181719929966183601 : ℝ) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) := by
      interval_cases b
      · exact hTv0.symm
    rw [hgx, hgy]
    have hmul : ∀ c1 c2 q : ℝ, (31181719929966183601 : ℝ) * c1 * ((31181719929966183601 : ℝ) * c2) * q =
        (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * (c1 * c2 * (q / D_A ^ 2)) := by
      intro c1 c2 q; rw [show (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * (c1 * c2 * (q / D_A ^ 2)) =
        (31181719929966183601 : ℝ) * c1 * ((31181719929966183601 : ℝ) * c2) * (D_A ^ 2 * (q / D_A ^ 2)) by ring, mul_div_cancel₀ q hDAne]
    exact hmul _ _ _
  erw [hBeq] at hB; rw [← hB, ← hH10] at hM; unfold D_A D_A_int at hM ⊢; push_cast at hM ⊢; linarith

private theorem sin_p3_hP11 (x y z : ℝ) :
    (28537045946628960405235797967771924189865855264815938604599880034552446866327706484743272163799034605757829520245435400192 : ℝ) * ((∑ a ∈ Finset.range 1, ∑ b ∈ Finset.range 1,
    chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
      ((((A_Q 11).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
    homChebU 11 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500))) =
    evalCheb3List sin_P_11 x y z := by
  have hTu0 := sin_p3_hTu0 x y z
  have hTv0 := sin_p3_hTv0 x y z
  have hH11 := sin_p3_hH11 x y z
  have hB := eval_band_compress_3d_fast (A_Q 11) [sin_Tu_0] [sin_Tv_0] sin_B_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hM := evalCheb3_mul_eq_fast sin_B_11 sin_H_11 sin_P_11 248908712394457676271278817128663379763456 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  have hBeq : (∑ i ∈ Finset.range 1, ∑ j ∈ Finset.range 1,
      evalCheb3List ([sin_Tu_0].getD i []) x y z * evalCheb3List ([sin_Tv_0].getD j []) x y z *
        (((A_Q 11).getD i []).getD j 0 : ℝ)) =
      (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * ∑ a ∈ Finset.range 1, ∑ b ∈ Finset.range 1,
        chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
          ((((A_Q 11).getD a []).getD b 0 : ℝ) / D_A ^ 2) := by
    have hDAne : D_A ^ 2 ≠ 0 := by have := hDA_pos; positivity
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a ha
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b hb
    have ha' : a < 1 := Finset.mem_range.mp ha; have hb' : b < 1 := Finset.mem_range.mp hb
    have hgx : evalCheb3List ([sin_Tu_0].getD a []) x y z = (31181719929966183601 : ℝ) * chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) := by
      interval_cases a
      · exact hTu0.symm
    have hgy : evalCheb3List ([sin_Tv_0].getD b []) x y z = (31181719929966183601 : ℝ) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) := by
      interval_cases b
      · exact hTv0.symm
    rw [hgx, hgy]
    have hmul : ∀ c1 c2 q : ℝ, (31181719929966183601 : ℝ) * c1 * ((31181719929966183601 : ℝ) * c2) * q =
        (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * (c1 * c2 * (q / D_A ^ 2)) := by
      intro c1 c2 q; rw [show (31181719929966183601 : ℝ) * (31181719929966183601 : ℝ) * D_A ^ 2 * (c1 * c2 * (q / D_A ^ 2)) =
        (31181719929966183601 : ℝ) * c1 * ((31181719929966183601 : ℝ) * c2) * (D_A ^ 2 * (q / D_A ^ 2)) by ring, mul_div_cancel₀ q hDAne]
    exact hmul _ _ _
  erw [hBeq] at hB; rw [← hB, ← hH11] at hM; unfold D_A D_A_int at hM ⊢; push_cast at hM ⊢; linarith

theorem sin_eval_p3pt (x y z : ℝ) :
    (28537045946628960405235797967771924189865855264815938604599880034552446866327706484743272163799034605757829520245435400192 : ℝ) * ∑ l : Fin 12,
      (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
        chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
          ((((A_Q l).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
      homChebU l.val ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500)) =
    evalCheb3List sin_p3pt x y z := by
  have hP0 := sin_p3_hP0 x y z
  have hP1 := sin_p3_hP1 x y z
  have hP2 := sin_p3_hP2 x y z
  have hP3 := sin_p3_hP3 x y z
  have hP4 := sin_p3_hP4 x y z
  have hP5 := sin_p3_hP5 x y z
  have hP6 := sin_p3_hP6 x y z
  have hP7 := sin_p3_hP7 x y z
  have hP8 := sin_p3_hP8 x y z
  have hP9 := sin_p3_hP9 x y z
  have hP10 := sin_p3_hP10 x y z
  have hP11 := sin_p3_hP11 x y z
  have hfin12 : ∀ f : Fin 12 → ℝ, ∑ l : Fin 12, f l =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + f 11)))))))))) := by
    intro f; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
  have hSum := evalCheb3_sum_eq_fast [(sin_P_0, 5652614486961954108931341582004725487643868004352), (sin_P_1, 87112285931760246646623899502532662132736), (sin_P_2, 42115259818449274517084222897922437545984), (sin_P_3, 324518553658426726783156020576256), (sin_P_4, 156891568818871954519615407652864), (sin_P_5, 1208925819614629174706176), (sin_P_6, 584466639231413433401344), (sin_P_7, 4503599627370496), (sin_P_8, 8709231603613696), (sin_P_9, 268435456), (sin_P_10, 32444416), (sin_P_11, 1)] sin_p3pt 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) x y z
  simp only [evalScaledCheb3Sum, add_zero] at hSum
  rw [hfin12]
  change (28537045946628960405235797967771924189865855264815938604599880034552446866327706484743272163799034605757829520245435400192 : ℝ) * (((∑ a ∈ Finset.range 6, ∑ b ∈ Finset.range 6,
    chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
      ((((A_Q 0).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
    homChebU 0 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500))) + (((∑ a ∈ Finset.range 6, ∑ b ∈ Finset.range 6,
    chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
      ((((A_Q 1).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
    homChebU 1 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500))) + (((∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range 5,
    chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
      ((((A_Q 2).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
    homChebU 2 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500))) + (((∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range 5,
    chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
      ((((A_Q 3).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
    homChebU 3 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500))) + (((∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 4,
    chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
      ((((A_Q 4).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
    homChebU 4 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500))) + (((∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 4,
    chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
      ((((A_Q 5).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
    homChebU 5 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500))) + (((∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3,
    chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
      ((((A_Q 6).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
    homChebU 6 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500))) + (((∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3,
    chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
      ((((A_Q 7).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
    homChebU 7 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500))) + (((∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2,
    chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
      ((((A_Q 8).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
    homChebU 8 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500))) + (((∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2,
    chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
      ((((A_Q 9).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
    homChebU 9 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500))) + (((∑ a ∈ Finset.range 1, ∑ b ∈ Finset.range 1,
    chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
      ((((A_Q 10).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
    homChebU 10 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500))) + ((∑ a ∈ Finset.range 1, ∑ b ∈ Finset.range 1,
    chebT a (2 * (((57 + 7 * x) / 50) ^ 2) / (7921 / 2500) - 1) * chebT b (2 * (((57 + 7 * y) / 50) ^ 2) / (7921 / 2500) - 1) *
      ((((A_Q 11).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
    homChebU 11 ((((57 + 7 * x) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * y) / 50) ^ 2) / (7921 / 2500)) ((((57 + 7 * x) / 50) * ((57 + 7 * y) / 50) * ((-625 + 3471 * z) / 4096)) / (7921 / 2500)))))))))))))) = _
  rw [← hP0, ← hP1, ← hP2, ← hP3, ← hP4, ← hP5, ← hP6, ← hP7, ← hP8, ← hP9, ← hP10, ← hP11] at hSum
  push_cast at hSum; linarith

end SpherePacking4DC36a.Cert
