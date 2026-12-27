import SectionBounds1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

theorem countable_strict_bound {S : M.obj} (s : M.sub S M.omegaOne)
    (b : M.AtMost S M.omega) :
    ∃ a, M.mem a M.omegaOne ∧ ∀ y, M.mem y S → M.mem y a := by
  have o := M.laws.omegaOne_spec
  obtain ⟨r,h⟩ := M.relate S (M.sUnion S) (M.env S) (fun u => M.mem (u 1) (u 0)) (by sets16410)
  change M.Rel S (M.sUnion S) r (fun i x => M.mem x i) at h
  have l : M.AtMost (M.sUnion S) M.omega := by
    refine cover_bound (r := r) ⟨M.omega_card,.inl rfl⟩ b ?_ ?_
    · intro x hx
      obtain ⟨i,hi,e⟩ := (M.laws.union_spec _ _).mp hx
      exact ⟨i,hi,(h.2 _ _ hi hx).mpr e⟩
    · intro i hi B hb
      refine ZFCModel.trans (sub_bound ?_) (below_one (s _ hi))
      intro x hx
      obtain ⟨u,v⟩ := (hb x).mp hx
      exact (h.2 _ _ hi u).mp v
  have ex : ∃ u, M.mem u M.omegaOne ∧ ¬M.mem u (M.sUnion S) := by
    apply byContradiction
    intro no
    exact smaller o.1 o.2.1 (ZFCModel.trans (sub_bound (fun u hu =>
      byContradiction fun hn => no ⟨u,hu,hn⟩)) l)
  obtain ⟨u,hu,t⟩ := ex
  obtain ⟨a,ha,j⟩ := larger ⟨o.1,.inr o.2.1⟩ hu
  refine ⟨a,ha,?_⟩
  intro y hy
  rcases o.1.1.2.2 _ _ (s y hy) hu with rfl|v|v
  · exact j
  · exact o.1.1.2.1 _ ha _ j _ v
  · exact (t ((M.laws.union_spec _ _).mpr ⟨_,hy,v⟩)).elim

theorem ground_majorant (E : GenericPair.{0}) (raw : E.relationNames)
    {A : E.ground.obj} {f : E.extension.obj}
    (hf : E.extension.Map f (E.includeGround A) (E.includeGround E.ground.omegaOne)) :
    ∃ h, E.ground.Map h A E.ground.omegaOne ∧ ∀ x, E.extension.mem x (E.includeGround A) →
      E.extension.mem (E.extension.app f x) (E.extension.app (E.includeGround h) x) := by
  let V := E.ground
  obtain ⟨r,q,u⟩ := possible_sections E raw hf
  obtain ⟨d,t⟩ := V.relate A V.omegaOne (push r (V.env V.omegaOne))
    (fun s => ∀ y, V.mem y (s 3) → V.atPair (s 2) (s 0) y → V.mem y (s 1)) (by sets16410)
  change V.Rel A V.omegaOne d (fun x a =>
    ∀ y, V.mem y V.omegaOne → V.atPair r x y → V.mem y a) at t
  obtain ⟨h,m,k⟩ := ZFCModel.select t (fun x hx => by
    obtain ⟨S,s⟩ := V.cut V.omegaOne (push r (V.env x))
      (fun v => V.atPair (v 1) (v 2) (v 0)) (by sets16410)
    change ∀ y, V.mem y S ↔ V.mem y V.omegaOne ∧ V.atPair r x y at s
    obtain ⟨a,ha,b⟩ := countable_strict_bound (fun _ w => ((s _).mp w).1 : V.sub S V.omegaOne)
      (q x hx S s)
    exact ⟨a,ha,fun _ hy e => b _ ((s _).mpr ⟨hy,e⟩)⟩)
  refine ⟨h,m,?_⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩ := (E.membership _ _).mp hx
  obtain ⟨y,hy,p⟩ := (E.membership _ _).mp (hf.2 _ hx).1
  rw [← p,(E.lift_map m).2 _ hz]
  exact (E.lift_mem _ _).mpr (k _ hz _ hy (u _ _ hz hy (p.symm ▸ (hf.2 _ hx).2)))

end IU1796.Lower
