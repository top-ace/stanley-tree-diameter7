import D7.ZeroPrivateRegular

/-!
# Specialization at z = 1 along the independent-zero locus

For fixed y > 1 set g = 1/t and z = (1+yt)/(1+t). All normalized
shares are regular at t = 0, where each becomes 1/y. Polynomial
identity therefore gives the full limiting equation at every y > 1.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

lemma OnRay.div {f g : ℚ → ℚ} (a : OnRay f) (b : OnRay g)
    (hn : ∀ x, 0≤x → g x≠0) : OnRay (fun x => f x/g x) := by
  obtain ⟨p,q,h⟩ := a
  obtain ⟨r,s,k⟩ := b
  refine ⟨p*s,q*r,fun x hx => ?_⟩
  obtain ⟨l,u⟩ := h x hx
  obtain ⟨m,v⟩ := k x hx
  rw [Polynomial.eval_mul,Polynomial.eval_mul,u,v]
  have hh := hn x hx
  refine ⟨mul_ne_zero l (mul_ne_zero hh m),?_⟩
  field_simp

lemma OnRay.pow {f : ℚ → ℚ} (a : OnRay f) (n : ℕ) : OnRay (fun x => f x^n) := by
  induction n with
  | zero => simpa using const_ray 1
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul a

lemma OnRay.origin {f g : ℚ → ℚ} (a : OnRay f) (b : OnRay g)
    (e : ∀ x, 0<x → f x=g x) : f 0=g 0 := by
  have h {f : ℚ → ℚ} (hf : OnRay f) : regularAtZero f := by
    obtain ⟨p,q,k⟩ := hf
    exact ⟨p,q,(k 0 le_rfl).1,fun x hx => (k x hx).2⟩
  exact regular_extend (h a) (h b) e

def axisZ (y t : ℚ) := (1+y*t)/(1+t)
def axisRate (y t : ℚ) (p : ℕ) := ((y*t+y^p)/(t+y^p))/y

lemma axis_relation (y : ℚ) {t : ℚ} (ht : 0<t) : y+t⁻¹ = axisZ y t*(1+t⁻¹) := by
  unfold axisZ
  field_simp
  ring

lemma axis_rate (y : ℚ) {t : ℚ} (ht : 0<t) (hy : 0<y) : axisRate y t=rateRatio y t⁻¹ := by
  funext p
  rw [axisRate,rateRatio,ratio,normal]
  have hn : 1+t⁻¹*y^p ≠ 0 := by positivity
  have hw : t+y^p ≠ 0 := by positivity
  field_simp

lemma axis_z_ray (y : ℚ) : OnRay (axisZ y) :=
  ((const_ray 1).add ((const_ray y).mul variable_ray)).div
    ((const_ray 1).add variable_ray) (by intro x hx;positivity)

lemma axis_rate_ray {y : ℚ} (hy : 0<y) (p : ℕ) : OnRay (fun x => axisRate y x p) :=
  (((const_ray y).mul variable_ray).add (const_ray (y^p))).div
    (variable_ray.add (const_ray (y^p))) (by intro x hx;positivity) |>.div
      (const_ray y) (fun _ _ => hy.ne')

lemma visible_ray {y : ℚ} (hy : 0<y) (s t : Trunk.Side) :
    OnRay (fun x => visibleScore y (axisZ y x) (axisRate y x) s t) := by
  have a : OnRay (fun x => excessTypes y (axisZ y x) s) := by
    apply OnRay.sum
    intro i
    exact (const_ray _).mul ((axis_z_ray y).pow _)
  have b : OnRay (fun x => ((allZero s t).map (axisRate y x)).prod) :=
    OnRay.prod _ (axis_rate_ray hy)
  exact (((axis_rate_ray hy (degree s)).sub (const_ray 1)).mul a).add
    ((b.sub (const_ray 1)).mul ((const_ray (y^degree t)).mul ((axis_z_ray y).pow (leaves t))))

variable {s t u v : Trunk.Side}

theorem Quiet.axis (e : Quiet s t u v) (h : zeroRows t≠0) {y : ℚ} (hy : 1<y) :
    visibleScore y 1 (fun _ => 1/y) s t = visibleScore y 1 (fun _ => 1/y) u v := by
  have hp := zero_lt_one.trans hy
  have k := OnRay.origin (visible_ray hp s t) (visible_ray hp u v) (by
    intro x hx
    rw [axis_rate y hx hp]
    exact e.visible_score y _ _ h hp (inv_pos.mpr hx) (axis_relation y hx))
  have he : axisRate y 0 = fun _ => 1/y := by
    funext i
    simp [axisRate,div_self (pow_pos hp i).ne']
  simpa only [he,axisZ,mul_zero,add_zero,div_one] using k

end D7.Zero
