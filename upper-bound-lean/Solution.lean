module

public import C36aUB.Defs
public import C36aUB.Cert.Params
public import C36aUB.Cert.DomainC0
public import C36aUB.Cert.DomainC1
public import C36aUB.Cert.DomainC2
public import C36aUB.Cert.DomainSfar
public import C36aUB.Cert.DomainSmid
public import C36aUB.Cert.DomainSin
public import C36aUB.Cert.DomainDBV

@[expose] public section

namespace SpherePacking4DC36a

open SpherePacking4DC36a.Cert

theorem spherePackingDensity4D_upper_bound :
    spherePackingDensity4D ≤ ENNReal.ofReal (targetUpperBound : ℝ) := by
  have htarget : (targetUpperBound : ℝ) = U_val := by
    unfold targetUpperBound U_val U_num U_den; push_cast; norm_num
  rw [htarget]
  exact spherePackingDensity4D_le_of_8domains
    cs_real A_L A_Q A_m D_A hDA_pos hA_ok hA_len hA_row
    F_L F_Q F_m D_F hDF_pos hF_ok hF_len hF_row
    U_val hU_nonneg hfhat0_pos hU_bound
    cert_hC0 cert_hC1 cert_hC2_seg0 cert_hC2_seg1
    cert_hS_far cert_hS_mid cert_hS_in cert_hD_BV

end SpherePacking4DC36a
