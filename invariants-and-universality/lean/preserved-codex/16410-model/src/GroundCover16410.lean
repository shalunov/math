import GraphNames16410

/-! The ground covering estimate follows from the newly proved internal
ccc. A possible-value row injects into a genuine antichain. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.GenericPair
open ZFCModel
universe u
variable (E : GenericPair.{u})

theorem ground_cover (raw : E.relationNames) {A B k : E.ground.obj} (hk : E.ground.InfiniteCard k)
    (le : E.ground.AtMost A k) {f : E.extension.obj}
    (hf : E.extension.Map f (E.includeGround A) (E.includeGround B)) :
    ∃ C, E.ground.sub C B ∧ E.ground.AtMost C k ∧
      ∀ x y, E.ground.mem x A → E.ground.mem y B →
        E.extension.atPair f (E.includeGround x) (E.includeGround y) → E.ground.mem y C := by
  let M := E.ground
  obtain ⟨P,a,p,hP,_,safe,read⟩ := E.graph_name raw hf
  obtain ⟨r,hr⟩ := M.relate A B (push P (push p (M.env a)))
    (fun s => ∃ q, M.mem q (s 2) ∧ M.sub (s 3) q ∧ active M (s 2) (s 4) q (s 0) (s 1))
    (by repeat first | apply Dactive | apply D.atom | apply D.sub | apply D.both | apply D.some)
  change M.Rel A B r (fun x y => ∃ q, M.mem q P ∧ M.sub p q ∧ active M P a q x y) at hr
  obtain ⟨C,hC⟩ := M.cut B (push A (M.env r))
    (fun s => ∃ x, M.mem x (s 1) ∧ M.atPair (s 2) x (s 0)) (by sets16410)
  change ∀ y, M.mem y C ↔ M.mem y B ∧ ∃ x, M.mem x A ∧ M.atPair r x y at hC
  have sub : M.sub C B := fun y u => ((hC _).mp u).1
  refine ⟨C,sub,cover_bound (r := r) hk le (fun _ t => ((hC _).mp t).2) ?_,?_⟩
  · intro x hx S hS
    obtain ⟨t,ht⟩ := M.relate S P (push p (push P (push a (M.env x))))
      (fun s => M.sub (s 2) (s 1) ∧ active M (s 3) (s 4) (s 1) (s 5) (s 0))
      (by apply D.both; apply D.sub; apply Dactive)
    change M.Rel S P t (fun y q => M.sub p q ∧ active M P a q x y) at ht
    have bound : M.sub S B := fun _ u => sub _ ((hS _).mp u).1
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
    have ωk : M.sub M.omega k := hk.2.elim
      (fun t => t.symm ▸ (show M.sub M.omega M.omega from fun _ h => h)) (hk.1.1.1 _)
    exact ZFCModel.trans low (ZFCModel.trans (E.build_ccc _ anti) (sub_bound ωk))
  · intro x y hx hy hit
    exact (hC _).mpr ⟨hy,_,hx,(hr.2 _ _ hx hy).mpr (read _ _ hx hy hit)⟩

end IU16410.GenericPair
