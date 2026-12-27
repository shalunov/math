import IU222VariationTails
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P Q : Real M → Prop} {X Y : Real M → Real M}
    {T : N M → Real M → Prop} {J : N M → Real M → N M}

theorem tally_mono (u : Indices M J) {n m : N M} (l : n ≤ m) (r : Real M) :
    tally J n r ≤ tally J m r := by
  obtain ⟨k,rfl⟩ := IU821FO.apart l
  apply D.ind (r:=fun j => tally J n r ≤ tally J (plus n j) r) _ _ _ k
  · exact (Num.const _).le (tallyD u ((Num.const _).add (Num.norm (V.root _))) (RV.const _))
  · rw [p0]; exact refl _
  intro j h
  rw [ps,tally_s u]; exact ll h (leP _ _)

theorem mass_tiny (p : Region M P) (b : N M) (z : ∀ a, MassLE P Q a b) : Vanishes P := by
  apply (units_null p).mpr
  intro k
  apply byContradiction
  intro h
  have g : 1 ≤ units P k := Sle.mpr ((zle _).resolve_left (Ne.symm h))
  let a := S (weighted b (S (units Q k)))
  have v := ll (wt_monoR _ g) (massLE_def.mp (z a) k)
  rw [wt_one] at v
  exact nlt v (next _)

def InfiniteVariation (P : Real M → Prop) (X Y : Real M → Real M)
    (T : N M → Real M → Prop) (i o d : N M) (r : Real M) :=
  ∀ k, ∃ n m, PersistentExcess P X Y T i o d k n m r

theorem infiniteD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (i o d : N M) :
    Region M (InfiniteVariation P X Y T i o d) := by
  intro Γ A r w
  let k := (Num.norm (V.last A)).up.up
  let n := (Num.norm (V.last A.up)).up
  let m := Num.norm (V.last A.up.up)
  exact D.allN (D.exN (D.exN (excessD p x y t i o d k n m w.up.up.up)))

theorem variation_null (ad : AD M) (p : Region M P) (x : SignalD M X)
    (y : SignalD M Y) (t : ChoiceDef M T) (i o d : N M) :
    Vanishes (InfiniteVariation P X Y T i o d) := by
  apply mass_tiny (Q:=P) (infiniteD p x y t i o d) (S 1)
  intro k
  let F := fun n r => ∃ m, PersistentExcess P X Y T i o d k n m r
  have f : ChoiceDef M F := by
    intro Γ A n r u v
    exact D.exN (excessD p x y t i o d (Num.const _) u.up (Num.norm (V.last _)) v.up)
  have q : Region M (fun r => ∃ n, F n r) := by
    intro Γ A r v
    exact D.exN (f (Num.norm (V.last _)) v.up)
  apply mass_restrict (infiniteD p x y t i o d) q (fun _ h => h k)
  apply mass_increasing ad p f _ (excess_tail ad p x y t i o d k)
  rintro n j l r ⟨m,w,u⟩
  refine ⟨m,w,fun b e => ll (u b e) ?_⟩
  exact tally_mono (predictableD p x y (stepSquareD (digitRanksD p x y t i b o d))
    o d b (square b)) l r

/-- Finite sum in the lower-limit test: uniformly in the internal
length, a sample-dependent finite bound works at arbitrarily fine
scales. No limit interchange or real-valued integral is postulated. -/
def FiniteVariation (P : Real M → Prop) (X Y : Real M → Real M)
    (T : N M → Real M → Prop) (i o d : N M) (r : Real M) :=
  P r → ∃ k, ∀ n m, ∃ b, m ≤ b ∧
    conditionalVariation P X Y T i o d b b n r < weighted (cubeScale b) k

theorem finite_variation (ad : AD M) (p : Region M P) (x : SignalD M X)
    (y : SignalD M Y) (t : ChoiceDef M T) (i o d : N M) :
    AE M (FiniteVariation P X Y T i o d) := by
  have z : AE M (fun r => ¬InfiniteVariation P X Y T i o d r) := by
    apply (raw_law ad (fun r => (infiniteD p x y t i o d r).neg)).mpr
    exact fun k => (variation_null ad p x y t i o d k).sub fun _ h => not_not.mp h
  apply z.imp
  intro r h v
  obtain ⟨k,e⟩ := not_forall.mp h
  refine ⟨k,fun n m => ?_⟩
  obtain ⟨b,g⟩ := not_forall.mp (fun l => e ⟨n,m,v,l⟩)
  have l : m ≤ b := byContradiction fun t => g fun a => (t a).elim
  exact ⟨b,l,(split_lt _ _).resolve_right fun a => g (fun _ => a)⟩

end IU222FO.Decode
