import IU641SplitTest
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


def agrees (M : Model.{u}) (L : M.obj) (j : N M) :=
  pick M.empty fun b => ∀ z, M.mem z b ↔ M.mem z (cantor M) ∧
    RawAt M L (top M 0 z) j = RawAt M L (top M 1 z) j

theorem agreesV (L : M.obj) {j : Γ → N M} (h : Num A j) :
    V A (fun a => agrees M L (j a)) := by
  unfold agrees
  apply V.pick (V.const _)
  unfold RawAt coord top
  repeat' first | with_reducible apply clsV | with_reducible apply armV | fo1

theorem agrees_spec (M : Model.{u}) (L : M.obj) (j : N M) (z : M.obj) :
    M.mem z (agrees M L j) ↔ M.mem z (cantor M) ∧
      RawAt M L (top M 0 z) j = RawAt M L (top M 1 z) j := by
  apply pick_set
  apply sep
  unfold RawAt coord top
  repeat' first | with_reducible apply clsV | with_reducible apply armV | fo1

theorem agrees_inv (M : Model.{u}) (L : M.obj) (j : N M) :
    TailInvariant M (agrees M L j) := by
  intro x y hx hy e
  rw [agrees_spec,agrees_spec,and_iff_right hx,and_iff_right hy]
  unfold RawAt
  rw [top_eq e 0,top_eq e 1]

theorem pair_base (ad : AD M) {L : M.obj} (g : GraphOn M L (Q M) (space M (Q M)))
    (inj : ∀ x y, M.mem x (Q M) → M.mem y (Q M) → read M L x = read M L y → x = y) :
    ∃ r, ∃ j : N M, M.mem r (cantor M) ∧ DenseCode M r ∧
      ∀ z, M.mem z (cantor M) → Through M r z →
        IsFirst (fun k => RawAt M L (top M 0 z) k ≠ RawAt M L (top M 1 z) k) j := by
  obtain ⟨s,e⟩ := IU823FO.seq_exists M (f:=fun n => deciding M (agrees M L n))
    (decidingV (agreesV _ (by fo)))
  obtain ⟨D,h,c⟩ := intersect_codes ad (s:=s) (fun n => by
    rw [arr,e]
    exact decides ad (fun _ u => ((agrees_spec _ _ _ _).mp u).1) (agrees_inv _ _ _))
  have coherent (x) (hx : M.mem x D) (n) :
      RawAt M L (top M 0 x) n = RawAt M L (top M 1 x) n ↔
        M.mem (agrees M L n) (largeSets M) := by
    have m := c n x hx
    rw [arr,e,deciding_spec] at m
    have a := m.2
    rw [agrees_spec,and_iff_right m.1] at a
    exact a
  obtain ⟨Y,y,diff⟩ := different_tops M
  obtain ⟨x,hx,u⟩ := (category_base M ad).2.1 D Y h y
  have ex : ∃ k, RawAt M L (top M 0 x) k ≠ RawAt M L (top M 1 x) k := by
    apply Classical.byContradiction
    intro no
    have all (n) : RawAt M L (top M 0 x) n = RawAt M L (top M 1 x) n :=
      Classical.byContradiction fun v => no ⟨n,v⟩
    have q (t) := (Q_spec M _).mpr ⟨_,top_real M t x,rfl⟩
    apply diff x u
    apply (cls_eq (top_real M 1 x)).mp
    apply inj _ _ (q 0) (q 1)
    apply M.ext
    intro z
    rw [((space_spec M _ _).mp (g.2 _ (q 0))).1 z,((space_spec M _ _).mp (g.2 _ (q 1))).1 z]
    exact exists_congr fun n => by unfold RawAt coord at all; simp only [all n]
  obtain ⟨j,n,b⟩ := first_exists
    (p:=fun k => RawAt M L (top M 0 x) k ≠ RawAt M L (top M 1 x) k)
    (by unfold RawAt coord; fo) ex
  obtain ⟨r,a,f,p⟩ := ((large_spec _ _).mp h).2
  refine ⟨r,j,a,f,?_⟩
  intro z hz l
  have same (k) := (coherent z (p _ hz l) k).trans (coherent x hx k).symm
  exact ⟨fun m => n ((same j).mp m),fun k hk m => b k hk (fun v => m ((same k).mpr v))⟩

end IU641.FO
