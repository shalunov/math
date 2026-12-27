import ListDichotomy1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

open IU16410.GenericPair

/-- Retain the graph of possible values instead of its total range.
    The selection of conditions and antichain proof follow GroundCover16410. -/
theorem possible_sections (E : GenericPair.{0}) (raw : E.relationNames)
    {A B : E.ground.obj} {f : E.extension.obj}
    (hf : E.extension.Map f (E.includeGround A) (E.includeGround B)) :
    ∃ r, (∀ x, E.ground.mem x A → ∀ S,
      (∀ y, E.ground.mem y S ↔ E.ground.mem y B ∧ E.ground.atPair r x y) →
        E.ground.AtMost S E.ground.omega) ∧
      ∀ x y, E.ground.mem x A → E.ground.mem y B →
        E.extension.atPair f (E.includeGround x) (E.includeGround y) → E.ground.atPair r x y := by
  let M := E.ground
  obtain ⟨P,a,p,hP,_,safe,read⟩ := E.graph_name raw hf
  obtain ⟨r,hr⟩ := M.relate A B (push P (push p (M.env a)))
    (fun s => ∃ q, M.mem q (s 2) ∧ M.sub (s 3) q ∧ active M (s 2) (s 4) q (s 0) (s 1))
    (by repeat first | apply Dactive | apply D.atom | apply D.sub | apply D.both | apply D.some)
  change M.Rel A B r (fun x y => ∃ q, M.mem q P ∧ M.sub p q ∧ active M P a q x y) at hr
  refine ⟨r,?_,fun x y hx hy hit => (hr.2 _ _ hx hy).mpr (read _ _ hx hy hit)⟩
  · intro x hx S hS
    obtain ⟨t,ht⟩ := M.relate S P (push p (push P (push a (M.env x))))
      (fun s => M.sub (s 2) (s 1) ∧ active M (s 3) (s 4) (s 1) (s 5) (s 0))
      (by apply D.both; apply D.sub; apply Dactive)
    change M.Rel S P t (fun y q => M.sub p q ∧ active M P a q x y) at ht
    have bound : M.sub S B := fun _ u => ((hS _).mp u).1
    obtain ⟨g,hg,e⟩ := select ht fun y hy =>
      (hr.2 _ _ hx (bound _ hy)).mp ((hS _).mp hy).2
    have same (y z) (u : M.mem y S) (v : M.mem z S) (q)
        (w : M.mem q P) (l : M.sub (M.app g y) q) (m : M.sub (M.app g z) q) : y = z :=
      Classical.byContradiction fun ne =>
        safe q w (fun _ b => l _ ((e _ u).1 _ b)) ⟨x,y,z,hx,bound _ u,bound _ v,ne,
          promote l (e _ u).2,promote m (e _ v).2⟩
    obtain ⟨D,hD⟩ := M.cut P (M.env g) (fun s => ∃ y, M.atPair (s 1) y (s 0)) (by sets16410)
    change ∀ q, M.mem q D ↔ M.mem q P ∧ ∃ y, M.atPair g y q at hD
    have anti : E.Antichain D := by
      refine ⟨fun _ u => (hP _).mp ((hD _).mp u).1,?_⟩
      rintro q u hq hu ⟨v,hv,b,c⟩
      obtain ⟨_,y,gy⟩ := (hD _).mp hq
      obtain ⟨_,z,gz⟩ := (hD _).mp hu
      have eq := same _ _ (pair_domain hg gy).1 (pair_domain hg gz).1 v ((hP _).mpr hv)
        (by rw [map_at hg gy]; exact b) (by rw [map_at hg gz]; exact c)
      subst z
      exact (map_at hg gy).symm.trans (map_at hg gz)
    have low : M.AtMost S D := by
      refine ⟨g,⟨hg.1,fun y hy => ⟨(hD _).mpr ⟨(hg.2 _ hy).1,y,(hg.2 _ hy).2⟩,
        (hg.2 _ hy).2⟩⟩,?_⟩
      intro y z u v eq
      exact same _ _ u v _ (hg.2 _ u).1 (fun _ h => h) (by rw [eq]; exact fun _ h => h)
    exact ZFCModel.trans low (E.build_ccc _ anti)
end IU1796.Lower
