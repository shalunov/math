import FirstJump.Scalar.Internal.Fair

/-! Exact finite lattice packing for the two-coefficient affine law.
The triangular change of coordinates uses the two remainders modulo
D and c-b, then two independent remainders modulo the scalar weights. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Scalar.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal.Rounding RR.Internal.Energy RR.Internal.Cubical
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
variable {Γ : Type u} {A : Ctx M Γ} {i j k l : Γ → N M}
variable {a b c d e f g h m n p q r s t x y z u₀ v₀ : N M}
variable {X Y Z R T W V U : Real M}

open RR.Internal.Listing.Lottery (pile pileD copies_card pile_iff)
variable {P Q : Real M → Prop} {F G : N M → Prop} {i₀ j₀ k₀ l₀ : N M}


theorem radix_lt (u : i₀ < d) (v : x < y) (j₀ : N M) : x ⊠ d ⊞ i₀ < y ⊠ d ⊞ j₀ := by
  have a := times_mono (Sle.mpr v) d
  rw [succ_mul] at a
  exact tll (strictR _ u) (ll a (leP _ _))

theorem radix_inj (u : i₀ < d) (v : j₀ < d)
    (e : x ⊠ d ⊞ i₀ = y ⊠ d ⊞ j₀) : x = y ∧ i₀ = j₀ := by
  have a : x = y := anti ((total _ _).resolve_right (fun h => ne_of_lt (radix_lt v h _) e.symm))
    ((total _ _).resolve_right (fun h => ne_of_lt (radix_lt u h _) e))
  subst y
  exact ⟨rfl,cancel e⟩

def affine (d b s t a : N M) := t ⊠ b ⊞ (s ⊠ d ⊞ a)
def micro (d b s t a i : N M) := b ⊠ scale d ⊞ (affine d b s t a ⊠ weight d b ⊞ i)
def det (d b c : N M) := d ⊠ (c ∸ b) ⊠ weight d b ⊠ weight d c

theorem micro_eq (d b s t a i : N M) :
    micro d b s t a i = numerator d s t b ⊞ (a ⊠ weight d b ⊞ i) := by
  simp only [micro,affine,numerator,offset,add_times,times_add];ac_rfl

theorem strip_weight (v : b ≤ c) (l : c ≤ d) (u : b ≤ d ∸ c) :
    weight d b ≤ weight d c := by
  apply strip_add (a:=(c ∸ b) ⊠ b)
  rw [comm _ (weight d b),comm _ (weight d c),balance v l]
  exact monoR _ (mul_le (refl _) u)

theorem affine_delta (v : b ≤ c) (d s t a k : N M) :
    affine d c s t (a ⊞ k) = affine d b s t a ⊞ (t ⊠ (c ∸ b) ⊞ k) := by
  have e : t ⊠ c = t ⊠ b ⊞ t ⊠ (c ∸ b) := by rw [← times_add,restore v]
  rw [affine,affine,e];ac_rfl

theorem determinant_identity (v : b ≤ c) (d : N M) :
    (weight d b ⊠ d) ⊠ (weight d c ⊠ c) =
    (weight d b ⊠ b) ⊠ (weight d c ⊠ d) ⊞ det d b c := by
  have e : weight d c ⊠ c = weight d c ⊠ b ⊞ weight d c ⊠ (c ∸ b) := by
    rw [← times_add,restore v]
  rw [e,times_add,det]
  ac_rfl

theorem micro_inj (u : i₀ < weight d b) (v : j₀ < weight d b)
    (e : micro d b s t a i₀ = micro d b x y h j₀) :
    affine d b s t a = affine d b x y h ∧ i₀ = j₀ :=
  radix_inj u v (cancel e)

theorem affine_inj (u : a < d) (v : h < d)
    (e : affine d b s t a = affine d b x t h) : s = x ∧ a = h :=
  radix_inj u v (cancel e)

theorem shear_inj {p₀ q₀ : N M} (v : b ≤ c) (u : a < d) (w : h < d)
    (l : p₀ < c ∸ b) (r : q₀ < c ∸ b)
    (e : affine d b s t a = affine d b x y h)
    (f : affine d c s t (a ⊞ p₀) = affine d c x y (h ⊞ q₀)) :
    s = x ∧ t = y ∧ a = h ∧ p₀ = q₀ := by
  rw [affine_delta v,affine_delta v,e] at f
  obtain ⟨rfl,rfl⟩ := radix_inj l r (cancel f)
  obtain ⟨rfl,rfl⟩ := affine_inj u w e
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem micro_range (u : b < d) (p : s < d) (q : t < d)
    (v : a < d ⊞ b) (w : i₀ < weight d b) :
    numerator d s t b ≤ micro d b s t a i₀ ∧
    micro d b s t a i₀ < numerator d (S s) (S t) (S b) ∧
    micro d b s t a i₀ < d ⊠ scale d := by
  have r : micro d b s t a i₀ < numerator d (S s) (S t) b := by
    rw [micro_eq,plus_one,plus_one t,coefficients_delta,unit_times,oneR,times_comm (weight d b)]
    have l := times_mono (Sle.mpr v) (weight d b)
    rw [succ_mul] at l
    exact strictR _ (tll (strictR _ w) l)
  have h := tll r (ordered (.inr (next _)) (Sle.mpr u) (Sle.mpr p) (Sle.mpr q) (refl _) (refl _))
  exact ⟨by rw [micro_eq];exact leP _ _,h,
    tll h (max_image (Sle.mpr u) (Sle.mpr p) (Sle.mpr q))⟩

def pixel (d x : N M) := slot 0 (scale d) x
def residual (d x : N M) := x ∸ (pixel d x ⊠ scale d)

theorem pixelD (d : N M) (v : Num A i) : Num A (fun z => pixel d (i z)) :=
  slotD (Num.const _) (Num.const _) v

theorem residualD (d : N M) (v : Num A i) : Num A (fun z => residual d (i z)) :=
  v.cut (timesD (pixelD d v) (Num.const _))

theorem pixel_spec (h : x < d ⊠ scale d) : pixel d x < d ∧ residual d x < scale d ∧
    x = pixel d x ⊠ scale d ⊞ residual d x ∧ x < S (pixel d x) ⊠ scale d := by
  obtain ⟨n,e⟩ := (casesN d).resolve_left (fun u => by rw [u,zeroL] at h;exact lt0 _ h)
  have a := slot_spec (u₀:=0) (zle x) (n:=n) (q:=scale d) (by rw [zp,← e];exact h)
  rw [zp,zp] at a
  have r := restore a.2.1
  refine ⟨tll (ltS.mpr a.1) (.inl e.symm),?_,r.symm,a.2.2⟩
  apply (split_lt _ _).resolve_right
  intro u
  apply nlt _ a.2.2
  rw [succ_mul]
  exact ll (monoR _ u) (.inl r)

theorem raster (u : b < d) (p : s < d) (q : t < d)
    (v : a < d ⊞ b) (w : i₀ < weight d b) :
    let x := micro d b s t a i₀
    pixel d x < d ∧ residual d x < scale d ∧ Box d s t b (pixel d x) ∧
      x = pixel d x ⊠ scale d ⊞ residual d x := by
  obtain ⟨l,h,r⟩ := micro_range u p q v w
  obtain ⟨y,i,e,z⟩ := pixel_spec r
  exact ⟨y,i,⟨ll l (.inr z),ll (ll (leP _ _) (.inl e.symm)) (.inr h)⟩,e⟩

theorem microD (d b : N M) (v : Num A i) (w : Num A j) (u : Num A k) (t : Num A l) :
    Num A (fun z => micro d b (i z) (j z) (k z) (l z)) :=
  (Num.const _).add ((timesD ((timesD w (Num.const _)).add
    ((timesD v (Num.const _)).add u)) (Num.const _)).add t)

end FirstJump.Scalar.Internal
