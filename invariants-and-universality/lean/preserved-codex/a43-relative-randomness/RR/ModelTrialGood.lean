import RR.ModelTrialBank
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

namespace Trial
open Path
variable {T : N M → Real M → Real M} {w l t : N M}
variable {A' : Moves M} {G : Real M → Prop} {g : Real M → Real M} {c : Coins A'.m} {p q z : Op M}

theorem same_path (d : FamilyD M T) (h : ∀ i, i < l → look t i = look w i) (x : Real M) :
    Path.act T t l x = Path.act T w l x ∧ Path.encode t l = Path.encode w l := by
  apply D.ind (r:=fun i => i ≤ l → Path.act T t i x = Path.act T w i x ∧
    Path.encode t i = Path.encode w i) _ _ _ l (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp ((eqD (actD d (Num.const _) i (RV.const _))
      (actD d (Num.const _) i (RV.const _))).and
        ((encodeD (Num.const _) i).eq (encodeD (Num.const _) i)))
  · intro _; rw [act0 d,act0 d,encode0,encode0];exact ⟨rfl,rfl⟩
  intro i ih u
  obtain ⟨a,b⟩ := ih (le_of_lt (Sle.mp u))
  rw [actS d,actS d,encodeS,encodeS,a,b,h i (Sle.mp u)]
  exact ⟨rfl,rfl⟩

theorem extension (d : FamilyD M T) (a : labels w l m) (v : i < m) (x : Real M) :
    ∃ t, labels t (S l) m ∧ Path.act T t (S l) x = T i (Path.act T w l x) ∧
      Path.encode t (S l) = Engine.node i (Path.encode w l) := by
  let f := fun j => if j < l then look w j else i
  have u : Inside f := graph_exists (by unfold f;fw)
  let t := tab (S l) f
  have g (j) (r : j < l) : look t j = look w j :=
    (look_tab u (ltS.mpr (.inr r))).trans (ite_eq_left r)
  have r : look t l = i := (look_tab u (next l)).trans (ite_eq_right (ir _))
  obtain ⟨y,b⟩ := same_path d g x
  refine ⟨t,?_,?_,?_⟩
  · intro j h
    rcases ltS.mp h with rfl|e
    · rwa [r]
    rw [g _ e]; exact a _ e
  · rw [actS d,y,r]
  rw [encodeS,b,r]

theorem labelsD {W L : Γ → N M} (w : Num A W) (l : Num A L) (m : N M) :
    D A (fun z => labels (W z) (L z) m) := by
  apply D.allN
  let j := Num.norm (V.last A)
  exact (j.lt l.up).imp ((w.up.look j).lt (Num.const _))

/-- Every depth, every word, two good endpoints. No intermediate
point is required to belong to the common good domain. -/
theorem accurate (sol : Solves c p q z) (a : Clean A' G) (v : Field (fun x => (g x).v))
    (f : WorksOn A' g G p q) (h : G x) (n : N M) (b : labels w l (eight A'.m))
    (e : G (Path.act A'.T w l x)) (y : Real M) :
    trial z (visible g x) n (Path.encode w l) y = visible g (Path.act A'.T w l x) := by
  apply D.ind (r:=fun n => ∀ w l, labels w l (eight A'.m) → G (Path.act A'.T w l x) →
    ∀ y, trial z (visible g x) n (Path.encode w l) y = visible g (Path.act A'.T w l x))
    _ _ _ n w l b e y
  · apply D.allN
    apply D.allN
    let i := (Num.norm (V.root M)).up.up
    let j := (Num.norm (V.last (base M))).up
    let k := Num.norm (V.last (base M).up)
    let r := actD A'.stepD j k (RV.const x)
    apply D.imp (labelsD j k _)
    apply D.imp (a.1 r)
    apply allR
    exact eqD (trialD z (RV.const _) i.up (encodeD j k).up (RV.view (V.last _)))
      (Reading.visible_map v r.up)
  · intro w l b e y
    rw [sol.1]
    exact f.1 _ _ b x h e
  intro n ih w l b e y
  rw [sol.2]
  let L := fun i => trial z (visible g x) n (Engine.node i (Path.encode w l)) (lane (S i) y)
  have t : RowsD L := fun i => branchD z _ _ _ i (laneD i.s (RV.const _))
  apply f.2.2 _ e L t _ _ (c.get y).1
  intro i j u
  obtain ⟨t,d,r,k⟩ := extension A'.stepD b j x
  have q := ih t _ d (r.symm ▸ u) (lane (S i) y)
  rw [r,k] at q
  exact q

end Trial

end Shift
end Lottery
end Listing
end RR.Internal
