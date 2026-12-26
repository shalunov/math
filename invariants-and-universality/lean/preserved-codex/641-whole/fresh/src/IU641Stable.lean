import IU641Trace
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

open InvariantsUniversality.Chapter6
namespace TailLift
variable {s : Fn M} {R I x y B : M.obj}


theorem callStable (a : Ready R x) (i w : N M) :
    ∃ b, ∀ y, Near x y b → call R x i w = call R y i w := by
  let k := cp i (lo w)
  let v := hi w
  let r := reply M R x k v
  have ar := follows a k v
  obtain ⟨b,h⟩ := boundN (p:=fun m j => lo (jump M R k v m) = j)
    (by intro Δ C m j u t; unfold jump; fw) (S r) (fun _ _ => ⟨_,rfl⟩)
  refine ⟨b,?_⟩
  intro y hy
  have same (m : N M) (hm : m ≤ r) : Follows M R x k v m ↔ Follows M R y k v m := by
    obtain ⟨_,l,rfl⟩ := h m (ltS.mpr hm)
    exact ⟨fun t j u z => (hy j (tll z l)).symm.trans (t j u z),
      fun t j u z => (hy j (tll z l)).trans (t j u z)⟩
  have f : IsFirst (Follows M R y k v) r :=
    ⟨(same r (refl _)).mp ar.1,fun m l q => ar.2 _ l ((same m (le_of_lt l)).mpr q)⟩
  exact (pick_spec f (fun _ t => first_unique t f)).symm

theorem stable (H : M.obj) (a : Ready R x) (n : N M) :
    ∃ b, ∀ y, Near x y b → state H R x n = state H R y n := by
  apply D.ind (r:=fun n => ∃ b, ∀ y, Near x y b → state H R x n = state H R y n) _ _ _ n
  · unfold Near
    repeat' first | with_reducible apply stateN | fo2
  · exact ⟨0,fun y _ => (zero H R x).trans (zero H R y).symm⟩
  rintro i ⟨b,h⟩
  obtain ⟨c,g⟩ := callStable a i (state H R x i)
  refine ⟨plus b c,?_⟩
  intro y hy
  have e := h y (fun j t => hy j (tll t (leP _ _)))
  have f := g y (fun j t => hy j (tll t (leQ _ _)))
  rw [succ,succ,← e]
  unfold tick respond
  rw [f]

def lifted (M : Model.{u}) (H R x : M.obj) :=
  unpack M (witness (ans H R x)).v

theorem liftedV (H R : M.obj) {x : Γ → M.obj} (h : V A x) :
    V A (fun a => lifted M H R (x a)) :=
  unpackV (ansV H R h).response.tape.v

theorem lifted_cont (H : M.obj) (a : Ready R x) (n : N M) :
    ∃ b, ∀ y, Near x y b → Square M (lifted M H R x) (lifted M H R y) n := by
  obtain ⟨b,u⟩ := boundN (p:=fun i b => ∀ y, Near x y b →
      state H R x (S i) = state H R y (S i)) (by
    intro Δ C i b hi hb
    unfold Near
    repeat' first | with_reducible apply stateN | fo2) (cp n n) (fun i _ => stable H a (S i))
  refine ⟨b,?_⟩
  intro y hy i j hi hj
  have l : cp i j < cp n n := cp_lt (tll (strictR _ hj) (monoL _ (le_of_lt hi)))
  obtain ⟨c,le,e⟩ := u _ l
  have eq := congrArg (fun w : N M => IU823FO.hi (IU823FO.hi (lo w))) (e y (fun q h => hy q (tll h le)))
  simp only [succ,tick,lo_cp,hi_cp] at eq
  have g : ans H R x (cp i j) = ans H R y (cp i j) := eq
  unfold lifted witness
  rw [unpack_bit,unpack_bit,(ansIn H R x).response.spec.2,(ansIn H R y).response.spec.2,
      response,response,g]

end TailLift
end IU641.FO
