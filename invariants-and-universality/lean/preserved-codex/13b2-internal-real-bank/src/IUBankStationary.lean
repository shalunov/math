import IUBankClub
/-! The common closure set meets every internal club at cofinality ω₁. -/

set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel.Bank13B2
open IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}


variable {X Y C B a : M.obj}

theorem uncountable_prefix (hc : Club M C) :
    ∃ a, M.mem a M.omegaTwo ∧
      ∃ Y, M.sub Y C ∧ M.sub Y a ∧ ¬M.AtMost Y M.omega := by
  apply Classical.byContradiction
  intro no
  have o := M.laws.omegaTwo_spec.1.1
  obtain ⟨r,hr⟩ := M.relate C C (M.env C) (fun s => M.mem (s 0) (s 1)) (by int16410)
  change M.Rel C C r M.mem at hr
  have wo : M.WellOrder C r := by
    refine ⟨?_,?_,?_⟩
    · intro x y hx hy
      rcases o.2.2 _ _ (hc.sub _ hx) (hc.sub _ hy) with e|e|e
      · exact .inl e
      · exact .inr (.inl ((hr.2 _ _ hx hy).mpr e))
      · exact .inr (.inr ((hr.2 _ _ hy hx).mpr e))
    · exact fun x hx e => not_self M x ((hr.2 _ _ hx hx).mp e)
    · rintro d sub ⟨z,hz⟩
      obtain ⟨x,hx,m⟩ := M.laws.foundation d (nonempty_set hz)
      exact ⟨x,hx,fun y hy e => m y ((hr.2 _ _ (sub _ hy) (sub _ hx)).mp e) hy⟩
  have sm : M.AtMost C M.omegaOne := by
    apply wellOrder_bound wo M.laws.omegaOne_spec.1.1
    intro x hx S sub low emb
    have all : M.sub S x := fun y hy => (hr.2 _ _ (sub _ hy) hx).mp (low _ hy)
    exact no ⟨x,hc.sub _ hx,S,sub,all,fun h =>
      smaller M.laws.omegaOne_spec.1 M.laws.omegaOne_spec.2.1 (trans emb h)⟩
  obtain ⟨b,hb,e⟩ := strict_bound hc.sub sm
  obtain ⟨z,hz,bz⟩ := hc.unb b hb
  exact not_self M b (o.2.1 _ hb _ (e _ hz) _ bz)

theorem add_countable {x : M.obj} (h : M.AtMost X M.omega)
    (he : ∀ z, M.mem z Y → M.mem z X ∨ z = x) : M.AtMost Y M.omega := by
  obtain ⟨g,hg,inj⟩ := h
  obtain ⟨R,hR⟩ := M.relate Y M.omega (push x (push M.empty (M.env g)))
    (fun s => (s 0 = s 2 ∧ s 1 = s 3) ∨ ∃ i, M.atPair (s 4) (s 0) i ∧
      s 1 = M.succ i) (by sets16410)
  change M.Rel Y M.omega R (fun z n => (z = x ∧ n = M.empty) ∨
    ∃ i, M.atPair g z i ∧ n = M.succ i) at hR
  apply disjoint_codes hR
  · intro z hz
    rcases he _ hz with t|t
    · exact ⟨_,M.laws.infinity.1.2 _ (hg.2 _ t).1,.inr ⟨_,(hg.2 _ t).2,rfl⟩⟩
    · exact ⟨_,M.laws.infinity.1.1,.inl ⟨t,rfl⟩⟩
  · rintro u v n _ _ _ (⟨e,k⟩|⟨i,p,s⟩) (⟨d,l⟩|⟨j,q,t⟩)
    · exact e.trans d.symm
    · exact (M.succ_ne j (t.symm.trans k)).elim
    · exact (M.succ_ne i (s.symm.trans l)).elim
    · have eq := M.succ_inj (pair_domain hg p).2 (pair_domain hg q).2 (s.symm.trans t)
      exact inj u v (pair_domain hg p).1 (pair_domain hg q).1
        ((map_at hg p).trans (eq.trans (map_at hg q).symm))

/-- The first cut with an uncountable trace has cofinality exactly ω₁. -/
theorem club_one (hc : Club M C) : ∃ a, M.mem a C ∧ M.Cofinality M.omegaOne a := by
  obtain ⟨z,hz,e⟩ := uncountable_prefix hc
  obtain ⟨D,hD⟩ := M.cut M.omegaTwo (push C (M.env M.omega))
    (fun s => ∃ Y, M.sub Y (s 1) ∧ M.sub Y (s 0) ∧ ¬M.AtMost Y (s 2)) (by sets16410)
  change ∀ a, M.mem a D ↔ M.mem a M.omegaTwo ∧
    ∃ Y, M.sub Y C ∧ M.sub Y a ∧ ¬M.AtMost Y M.omega at hD
  obtain ⟨a,ha,min⟩ := M.laws.foundation D (nonempty_set ((hD _).mpr ⟨hz,e⟩))
  obtain ⟨a2,Y,yc,ya,big⟩ := (hD _).mp ha
  have o := M.laws.omegaTwo_spec.1.1
  have oa := ord_mem o a2
  have small (x) (hx : M.mem x a) (T) (tc : M.sub T C) (tx : M.sub T x) :
      M.AtMost T M.omega := Classical.byContradiction fun n =>
    min x hx ((hD _).mpr ⟨o.1 _ a2 _ hx,T,tc,tx,n⟩)
  have le (x) (hx : M.mem x a) (T) (ty : M.sub T Y)
      (h : ∀ y, M.mem y T → y = x ∨ M.mem y x) : M.AtMost T M.omega := by
    obtain ⟨S,hS⟩ := M.cut T (M.env x) (fun s => M.mem (s 0) (s 1)) (by int16410)
    refine add_countable (x := x) (small x hx S
      (fun y hy => yc _ (ty _ ((hS _).mp hy).1)) (fun _ hh => ((hS _).mp hh).2)) ?_
    intro y hy
    exact (h _ hy).elim Or.inr (fun t => .inl ((hS _).mpr ⟨hy,t⟩))
  have ne : ∃ i, M.mem i a := by
    apply Classical.byContradiction
    intro no
    apply big
    exact sub_bound (fun i h => (no ⟨i,ya _ h⟩).elim)
  refine ⟨a,hc.closed a a2 ⟨ne,?_⟩,M.laws.omegaOne_spec.1,?_,?_⟩
  · intro x hx
    apply Classical.byContradiction
    intro n
    apply big
    apply le x hx Y (fun _ q => q)
    intro y hy
    rcases oa.2.2 _ _ (ya _ hy) hx with t|t|t
    · exact .inl t
    · exact .inr t
    · exact (n ⟨y,yc _ hy,ya _ hy,t⟩).elim
  · obtain ⟨g,hg,sur⟩ := onto_of_small (ordinal_small a2) ne
    refine ⟨g,hg,?_⟩
    intro i hi
    obtain ⟨j,hj,eq⟩ := sur _ hi
    exact ⟨j,hj,.inl eq.symm⟩
  · rintro b hb ⟨f,hf,cof⟩
    obtain ⟨R,hR⟩ := M.relate b Y (M.env f)
      (fun s => ∃ j, M.atPair (s 2) (s 0) j ∧ (s 1 = j ∨ M.mem (s 1) j)) (by int16410)
    change M.Rel b Y R (fun i y => ∃ j, M.atPair f i j ∧ (y = j ∨ M.mem y j)) at hR
    apply big
    apply cover_bound (r := R) ⟨M.omega_card,.inl rfl⟩ (below_one hb)
    · intro y hy
      obtain ⟨i,hi,q⟩ := cof _ (ya _ hy)
      exact ⟨i,hi,(hR.2 _ _ hi hy).mpr ⟨_,(hf.2 _ hi).2,q⟩⟩
    · intro i hi T hT
      apply le _ (hf.2 _ hi).1 T (fun _ h => ((hT _).mp h).1)
      intro y hy
      obtain ⟨u,v⟩ := (hT _).mp hy
      obtain ⟨j,q,e⟩ := (hR.2 _ _ hi u).mp v
      rw [map_at hf q]
      exact e

theorem reflect_at (hc : Club M C) (hb : M.Map B M.omegaTwo M.omegaTwo) :
    ∃ a, M.mem a C ∧ M.Cofinality M.omegaOne a ∧ closedUnder M B a := by
  obtain ⟨X,hX,sub,t⟩ := joint_club hc hb
  obtain ⟨a,ha,cf⟩ := club_one hX
  exact ⟨a,sub _ ha,cf,t _ ha⟩

end IU16410.ZFCModel.Bank13B2
