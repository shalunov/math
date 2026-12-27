import IU882CoinPairs
open IU823FO IU16410 IU882 IU821FO Classical
noncomputable section
namespace IU882.Coin
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2200000
set_option maxRecDepth 4200
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M} {r t : Γ → Real M}
variable {P T : Real M → Prop} {B x y z : Real M} {j k m n w : N M}

namespace Pairing
variable (g : Pairing M)
def project (n : N M) (w : N M) := Cyl (g.left (unword w)) n
def embed (n : N M) (x : Real M) (w : N M) := Cyl (g.put x (unword w)) (ev n)

theorem projection (n : N M) : Inside (g.project n) :=
  graph_exists (cylD (g.first (unwordD (Num.norm (V.root M)))) (Num.const _))
theorem embedding (n : N M) (x : Real M) : Inside (g.embed n x) :=
  graph_exists (cylD (g.form (RV.const _) (unwordD (Num.norm (V.root M)))) (Num.const _))

theorem readback (n : N M) (x : Real M) (a : Level n w) :
    g.project n (g.embed n x w) = Cyl x n ∧
    Cyl (g.right (unword (g.embed n x w))) n = w := by
  obtain ⟨y,rfl⟩ := a
  obtain ⟨p,q⟩ := g.recover (x:=x) (y:=unword (Cyl y n)) (n:=n) (agreeCyl (unword_cyl _))
  exact ⟨(cyl_eq p).symm,(cyl_eq q).symm.trans (cyl_eq (agreeCyl (unword_cyl _))).symm⟩

theorem section_le (B : Real M) (k n : N M) (x : Real M) :
    size (g.sectionAt B k n x) n ≤
      count (fun w => Hit B k (ev n) w ∧ g.project n w = Cyl x n) := by
  let Z := fun w => Hit B k (ev n) w ∧ g.project n w = Cyl x n
  have q : LocalPred M Z := fun a => (hit_pred B k (ev n) a).and
    (((FnV.fixed (g.projection n)).call a).eq (Num.const _))
  apply (size_card (g.region B k n x) _).le
    (finite_level (n:=ev n) q fun _ a => hit_level a.1) (g.embedding n x)
  · rintro w ⟨y,rfl,h⟩
    exact ⟨⟨_,rfl,g.localY B k n x y _ (agreeCyl (unword_cyl _)) h⟩,
      (g.readback _ _ ⟨y,rfl⟩).1⟩
  · rintro _ _ ⟨y,rfl,_⟩ ⟨z,rfl,_⟩ e
    exact (g.readback n x ⟨y,rfl⟩).2.symm.trans
      ((congrArg (fun w => Cyl (g.right (unword w)) n) e).trans (g.readback n x ⟨z,rfl⟩).2)

theorem markov (d : Bound B (plus j k)) (n : N M) :
    stretch (size (g.heavy B (plus j k) j n) n) k ≤ pow n := by
  have H : Region M (g.heavy B (plus j k) j n) := g.heavyR B (plus j k) j n
  have t : stretch (size (g.heavy B (plus j k) j n) n) n ≤
      stretch (charge B (plus j k) (ev n)) j := by
    apply fibre_count (slice_local H n) (hit_pred _ _ _) (size_card H _)
      (hit_count _ _ _) (g.projection n)
    rintro _ ⟨x,rfl,h⟩
    exact ll (.inr ((total _ _).resolve_left h)) (stretch_mono _ (g.section_le _ _ _ _))
  have b := (bound_iff _ _).mp d (ev n)
  rw [stretch_assoc,ev,pow_add] at b
  apply cancel_stretch (n:=n)
  rw [stretch_swap]
  exact ll (stretch_mono _ t) b

theorem exception (d : Bound B (plus j k)) (p : ∀ z, P z → OpenAt B (plus j k) z) :
    Thin (fun x => ¬Thin (fun y => P (g.put x y)) j) k := by
  apply thin_stages (g.formHeavy B (plus j k) j) (g.heavyL _ _ _)
    (g.heavy_up _ _ _) (g.markov d)
  intro x h
  apply byContradiction; intro t
  apply h
  apply thin_stages (F:=fun n => g.sectionAt B (plus j k) n x)
    (fun a b => stageD (RV.const _) (Num.const _) (a.add a) (g.form (RV.const _) b))
    (fun n => g.localY _ _ _ _) (fun l => g.up _ _ l x)
    (fun n => not_not.mp fun e => t ⟨n,e⟩)
  intro y a
  obtain ⟨n,u⟩ := (covered _ _ _).mp (p _ a)
  exact ⟨n,stage_mono (leP _ _) _ u⟩

/-- A null paired event has null sections off a null exceptional set.
The exceptional set is tested against *every* model dyadic budget. -/
theorem sections (ad : AD M) (r : Region M P) (h : Null P) :
    Null (fun x => ¬Null (fun y => P (g.put x y))) := by
  let F := fun j x => ¬Thin (fun y => P (g.put x y)) j
  have d : ChoiceDef M F := by
    intro Γ A i x a b
    apply D.neg; apply D.exR
    let U := RV.view (V.last A)
    apply D.and (boundD U a.up)
    apply D.allR
    let y := RV.view (V.last A.up)
    exact (r (g.form b.up.up y)).imp (openD U.up a.up.up y)
  intro k
  have u (j) : Thin (F j) (plus k (S j)) := by
    obtain ⟨B,b,v⟩ := h (plus j (plus k (S j)))
    exact g.exception b v
  exact (thin_sum ad d u).sub fun _ a => not_forall.mp a

end Pairing
end IU882.Coin
