import FirstJump.Scalar.Internal.Raster

/-! The probability measure is the native fair-cylinder size. Forced target
events quantify over *both* expansions and arbitrary model-coded target sets. -/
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


def ForceOne (X : Real M) (Q : Real M → Prop) (n : N M) (r : Real M) :=
  ∀ Y, Cell (evenTape r) (oddTape r) X Y n → Q Y
def ForceTwo (X Z : Real M) (Q : Real M → Prop) (n : N M) (r : Real M) :=
  ∀ Y W, Cell (evenTape r) (oddTape r) X Y n → Cell (evenTape r) (oddTape r) Z W n →
    Q (join Y W)

theorem forceOneR (q : Region M Q) (X : Real M) (n : N M) : Region M (ForceOne X Q n) := by
  intro Γ A r v
  apply allR
  let y := RV.view (V.last A)
  exact (cellD (evenD v.up) (oddD v.up) (RV.const _) y (Num.const _)).imp (q y)

theorem forceTwoR (q : Region M Q) (X Z : Real M) (n : N M) : Region M (ForceTwo X Z Q n) := by
  intro Γ A r v
  apply allR; apply allR
  let y := (RV.view (V.last A)).up
  let w := RV.view (V.last A.up)
  let l := evenD v.up.up
  let h := oddD v.up.up
  exact (cellD l h (RV.const _) y (Num.const _)).imp
    ((cellD l h (RV.const _) w (Num.const _)).imp (q (y.join w)))

theorem forceOneL (Q : Real M → Prop) (X : Real M) (n : N M) : Local (ev n) (ForceOne X Q n) := by
  intro r s a v Y h
  apply v
  unfold Cell
  rw [rank_agree (pair_agreement a).1,rank_agree (pair_agreement a).2]
  exact h

theorem forceTwoL (Q : Real M → Prop) (X Z : Real M) (n : N M) :
    Local (ev n) (ForceTwo X Z Q n) := by
  intro r s a v Y W h k
  apply v
  · unfold Cell
    rw [rank_agree (pair_agreement a).1,rank_agree (pair_agreement a).2]
    exact h
  unfold Cell
  rw [rank_agree (pair_agreement a).1,rank_agree (pair_agreement a).2]
  exact k

theorem forceOne_up (l : n ≤ m) (v : ForceOne X Q n R) : ForceOne X Q m R :=
  fun Y h => v Y (cell_mono l h)

theorem forceTwo_up (l : n ≤ m) (v : ForceTwo X Z Q n R) : ForceTwo X Z Q m R :=
  fun Y W h k => v Y W (cell_mono l h) (cell_mono l k)

def marginalMap (d b z : N M) :=
  let x := micro d b (lo (hi (hi z))) (hi (hi (hi z))) (lo z) (lo (hi z))
  cp (hi (hi (hi z))) (cp (residual d x) (pixel d x))

theorem marginal_inside (d b : N M) : Inside (marginalMap d b) := by
  let z := Num.norm (V.root M)
  have x := microD d b z.hi.hi.lo z.hi.hi.hi z.lo z.hi.lo
  exact graph_exists (z.hi.hi.hi.cp ((residualD d x).cp (pixelD d x)))

theorem marginal_count (q : Region M Q) (X : Real M) (n : N M) :
    weight (pow n) (rank X n) ⊠ size (ForceOne X Q n) (ev n) ≤ scale (pow n) ⊠ size Q n := by
  let d := pow n
  let b := rank X n
  have p : Region M (ForceOne X Q n) := forceOneR q X n
  have u := copies (weight d b) (pairRanksD p n) (pairRanks_card p n)
  have v := copies (scale d) (ranksD q n) (ranks_card q n)
  apply strip_mul (pow_pos n)
  rw [times_comm _ (pow n),times_comm (scale _ ⊠ _) (pow n)]
  apply (copies d (copiesD _ (pairRanksD p n)) u).le
    (copies d (copiesD _ (ranksD q n)) v) (marginal_inside d b)
  · rintro _ ⟨a,_,l,⟨i,_,w,⟨R,T,rfl,h⟩,rfl⟩,rfl⟩
    simp only [marginalMap,lo_cp,hi_cp,CopiesOf,pile_iff]
    obtain ⟨j,k,z,_⟩ := raster (rank_bound X n) (rank_bound R n) (rank_bound T n)
      (tll l (leP _ _)) w
    obtain ⟨Y,e⟩ := rank_onto j
    refine ⟨rank_bound T n,k,Y,h Y ?_,e⟩
    rw [(unpair _ _).1,(unpair _ _).2,Cell,e]
    exact z
  rintro _ _ ⟨a,_,l,⟨i,_,w,⟨R,T,rfl,_⟩,rfl⟩,rfl⟩
    ⟨a',_,l',⟨i',_,w',⟨R',T',rfl,_⟩,rfl⟩,rfl⟩ e
  simp only [marginalMap,lo_cp,hi_cp] at e
  obtain ⟨t,u⟩ := cp_inj e
  obtain ⟨r,y⟩ := cp_inj u
  have z := (raster (rank_bound X n) (rank_bound R n) (rank_bound T n) (tll l (leP _ _)) w).2.2.2
  have z' := (raster (rank_bound X n) (rank_bound R' n) (rank_bound T' n) (tll l' (leP _ _)) w').2.2.2
  dsimp only [d,b] at r y
  rw [y,r] at z
  obtain ⟨m,rfl⟩ := micro_inj w w' (z.trans z'.symm)
  rw [t] at m
  obtain ⟨s,rfl⟩ := affine_inj l l' m
  rw [s,t]

def jointMap (d b c z : N M) :=
  let a := lo z
  let k := lo (hi z)
  let i := lo (hi (hi z))
  let j := lo (hi (hi (hi z)))
  let s := lo (hi (hi (hi (hi z))))
  let t := hi (hi (hi (hi (hi z))))
  let x := micro d b s t a i
  let y := micro d c s t (a ⊞ k) j
  cp (residual d x) (cp (residual d y) (cp (pixel d x) (pixel d y)))

theorem joint_inside (d b c : N M) : Inside (jointMap d b c) := by
  let z := Num.norm (V.root M)
  let w := z.hi.hi.hi.hi
  have x := microD d b w.lo w.hi z.lo z.hi.hi.lo
  have y := microD d c w.lo w.hi (z.lo.add z.hi.lo) z.hi.hi.hi.lo
  exact graph_exists ((residualD d x).cp ((residualD d y).cp ((pixelD d x).cp (pixelD d y))))

theorem offset_bound (u : a < d) (v : k₀ < c ∸ b) (l : b ≤ c) : a ⊞ k₀ < d ⊞ c := by
  have e : c ∸ b ≤ c := by simpa only [restore l] using leQ b (c ∸ b)
  exact llt (monoL _ (.inr u)) (strictR _ (tll v e))

theorem same_micro (a : x < d ⊠ scale d) (b : y < d ⊠ scale d)
    (h : residual d x = residual d y) (e : pixel d x = pixel d y) : x = y := by
  have w := (pixel_spec a).2.2.1
  rw [h,e] at w
  exact w.trans (pixel_spec b).2.2.1.symm

theorem joint_count (q : Region M Q) (l : rank X n ≤ rank Z n) :
    det (pow n) (rank X n) (rank Z n) ⊠ size (ForceTwo X Z Q n) (ev n) ≤
      scale (pow n) ⊠ scale (pow n) ⊠ size Q (ev n) := by
  let d := pow n
  let b := rank X n
  let c := rank Z n
  have p : Region M (ForceTwo X Z Q n) := forceTwoR q X Z n
  let F := PairRanks (ForceTwo X Z Q n) n
  have f : LocalPred M F := pairRanksD p n
  have u := copies (weight d c) f (pairRanks_card p n)
  have v := copies (weight d b) (copiesD _ f) u
  have g := copies (c ∸ b) (copiesD _ (copiesD _ f)) v
  have h := copies d (copiesD _ (copiesD _ (copiesD _ f))) g
  have w := copies (scale d) (pairRanksD q n) (pairRanks_card q n)
  rw [det,assoc_mul,assoc_mul,assoc_mul,assoc_mul (scale _) (scale _)]
  apply h.le (copies (scale d) (copiesD _ (pairRanksD q n)) w) (joint_inside d b c)
  · rintro _ ⟨a,_,u,⟨k,_,v,⟨i,_,p,⟨j,_,q,⟨R,T,rfl,z⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    simp only [jointMap,lo_cp,hi_cp,CopiesOf,pile_iff]
    obtain ⟨y,x,h₁,_⟩ := raster (rank_bound X n) (rank_bound R n) (rank_bound T n)
      (tll u (leP _ _)) p
    obtain ⟨w,t,h₂,_⟩ := raster (rank_bound Z n) (rank_bound R n) (rank_bound T n)
      (offset_bound u v l) q
    obtain ⟨Y,e⟩ := rank_onto y
    obtain ⟨W,r⟩ := rank_onto w
    refine ⟨x,t,Y,W,by rw [e,r],z Y W ?_ ?_⟩
    · rw [(unpair _ _).1,(unpair _ _).2,Cell,e];exact h₁
    rw [(unpair _ _).1,(unpair _ _).2,Cell,r];exact h₂
  rintro _ _ ⟨a,_,u,⟨k,_,v,⟨i,_,p,⟨j,_,q,⟨R,T,rfl,_⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    ⟨a',_,u',⟨k',_,v',⟨i',_,p',⟨j',_,q',⟨R',T',rfl,_⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ e
  simp only [jointMap,lo_cp,hi_cp] at e
  obtain ⟨r,s⟩ := cp_inj e
  obtain ⟨t,w⟩ := cp_inj s
  obtain ⟨x,y⟩ := cp_inj w
  have m := same_micro
    (micro_range (rank_bound X n) (rank_bound R n) (rank_bound T n) (tll u (leP _ _)) p).2.2
    (micro_range (rank_bound X n) (rank_bound R' n) (rank_bound T' n) (tll u' (leP _ _)) p').2.2 r x
  have m' := same_micro
    (micro_range (rank_bound Z n) (rank_bound R n) (rank_bound T n) (offset_bound u v l) q).2.2
    (micro_range (rank_bound Z n) (rank_bound R' n) (rank_bound T' n) (offset_bound u' v' l) q').2.2 t y
  obtain ⟨h₁,rfl⟩ := micro_inj p p' m
  obtain ⟨h₂,rfl⟩ := micro_inj q q' m'
  obtain ⟨s₀,t₀,rfl,rfl⟩ := shear_inj l u u' v v' h₁ h₂
  rw [s₀,t₀]

end FirstJump.Scalar.Internal
