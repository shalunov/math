import IU13BNativeMSTowerRankTests

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def NumberCut (M : ZFCModel.{0}) (Q d i A : M.obj) :=
  ∀ a, M.mem a A ↔ M.mem a Q ∧ ∃ j, M.mem j i ∧ M.atPair d a j

def OrderCut (M : ZFCModel.{0}) (R A B : M.obj) :=
  ∀ z, M.mem z B ↔ ∃ a b, M.mem a A ∧ M.mem b A ∧ z = M.ordered a b ∧ M.atPair R a b

theorem number_cut_small {Q d i A : M.obj} (dm : M.Map d Q M.omega)
    (di : M.InjOn d Q) (cut : NumberCut M Q d i A) : M.AtMost A i := by
  obtain ⟨F,r⟩ := M.relate A i (M.env d) (fun s => M.atPair (s 2) (s 0) (s 1)) (by sets16410)
  change M.Rel A i F (M.atPair d) at r
  obtain ⟨fm,p⟩ := r.map (by
    intro a aa
    obtain ⟨aq,j,ji,aj⟩ := (cut _).mp aa
    exact ⟨j,ji,aj,fun b _ ab => (map_at dm ab).symm.trans (map_at dm aj)⟩)
  exact ⟨F,fm,fun a b aa ba e => di _ _ ((cut _).mp aa).1 ((cut _).mp ba).1
    ((map_at dm (p _ aa)).trans (e.trans (map_at dm (p _ ba)).symm))⟩

theorem exact_number_cut_orders {Q R d : M.obj}
    (dm : M.Map d Q M.omega) (di : M.InjOn d Q) :
    ∃ A B S O, M.Map S M.omega A ∧ M.Map O M.omega B ∧
    (∀ i, M.mem i M.omega → NumberCut M Q d i (M.app S i) ∧
      OrderCut M R (M.app S i) (M.app O i) ∧
      M.AtMost (M.app S i) i) ∧
    (∀ i j, M.mem i M.omega → M.mem j M.omega → M.sub i j →
      M.sub (M.app S i) (M.app S j) ∧
      ∀ a b, M.atPair (M.app O i) a b → M.atPair (M.app O j) a b) ∧
    ∀ a b, M.mem a Q → M.mem b Q → M.atPair R a b →
      ∃ i, M.mem i M.omega ∧ M.atPair (M.app O i) a b := by
  obtain ⟨S,s⟩ := M.relate M.omega (M.power Q) (push Q (M.env d))
    (fun q => NumberCut M (q 2) (q 3) (q 0) (q 1))
    (by unfold NumberCut; sets16410)
  change M.Rel M.omega (M.power Q) S (fun i A => NumberCut M Q d i A) at s
  obtain ⟨sm,spec⟩ := s.map (by
    intro i _
    obtain ⟨A,h⟩ := M.cut Q (push i (M.env d))
      (fun q => ∃ j, M.mem j (q 1) ∧ M.atPair (q 2) (q 0) j) (by sets16410)
    change NumberCut M Q d i A at h
    refine ⟨A,(M.laws.power_spec _ _).mpr (fun a aa => ((h a).mp aa).1),h,?_⟩
    intro B _ b
    exact M.laws.ext _ _ (fun t => (b t).trans (h t).symm))
  obtain ⟨W,w⟩ := M.cartesian Q Q
  obtain ⟨O,o⟩ := M.relate M.omega (M.power W) (push S (M.env R))
    (fun q => ∃ A, M.atPair (q 2) (q 0) A ∧ OrderCut M (q 3) A (q 1))
    (by unfold OrderCut; sets16410)
  change M.Rel M.omega (M.power W) O (fun i B =>
    ∃ A, M.atPair S i A ∧ OrderCut M R A B) at o
  obtain ⟨om,read⟩ := o.map (by
    intro i iw
    let A := M.app S i
    obtain ⟨B,h⟩ := M.cut W (push A (M.env R))
      (fun q => ∃ a b, M.mem a (q 1) ∧ M.mem b (q 1) ∧ q 0 = M.ordered a b ∧ M.atPair (q 2) a b)
      (by sets16410)
    change ∀ z, M.mem z B ↔ M.mem z W ∧ ∃ a b, M.mem a A ∧ M.mem b A ∧ z = M.ordered a b ∧ M.atPair R a b at h
    have p : OrderCut M R A B := by
      intro z
      rw [h]
      constructor
      · exact And.right
      · rintro ⟨a,b,aa,ba,rfl,rab⟩
        exact ⟨(w _).mpr ⟨_,_,((spec _ iw _).mp aa).1,((spec _ iw _).mp ba).1,rfl⟩,_,_,aa,ba,rfl,rab⟩
    refine ⟨B,(M.laws.power_spec _ _).mpr (fun z hz => ((h z).mp hz).1),
      ⟨_,(sm.2 _ iw).2,p⟩,?_⟩
    rintro B' _ ⟨A',a',H⟩
    rw [←map_at sm a'] at H
    exact M.laws.ext _ _ (fun z => (H z).trans (p z).symm))
  have ors i (iw : M.mem i M.omega) : OrderCut M R (M.app S i) (M.app O i) := by
    obtain ⟨A',a',r⟩ := read _ iw
    rw [←map_at sm a'] at r
    exact r
  refine ⟨_,_,S,O,sm,om,fun i iw => ⟨spec _ iw,ors _ iw,number_cut_small dm di (spec _ iw)⟩,?_,?_⟩
  · intro i j iw jw ij
    have sub : M.sub (M.app S i) (M.app S j) := fun a ha => by
      obtain ⟨aq,k,ki,ak⟩ := (spec _ iw _).mp ha
      exact (spec _ jw _).mpr ⟨aq,k,ij _ ki,ak⟩
    refine ⟨sub,fun a b ab => ?_⟩
    obtain ⟨x,y,xa,ya,e,xy⟩ := (ors _ iw _).mp ab
    exact (ors _ jw _).mpr ⟨x,y,sub _ xa,sub _ ya,e,xy⟩
  · intro a b aq bq ab
    have da := dm.2 _ aq
    have db := dm.2 _ bq
    have q : ∃ i, M.mem i M.omega ∧ M.mem (M.app d a) i ∧ M.mem (M.app d b) i := by
      rcases M.omega_ord.2.2 _ _ da.1 db.1 with e|e|e
      · have z : M.mem (M.app d a) (M.succ (M.app d a)) := (M.mem_succ _ _).mpr (.inr rfl)
        exact ⟨_,M.laws.infinity.1.2 _ da.1,z,by rw [←e]; exact z⟩
      · exact ⟨_,M.laws.infinity.1.2 _ db.1,(M.mem_succ _ _).mpr (.inl e),(M.mem_succ _ _).mpr (.inr rfl)⟩
      · exact ⟨_,M.laws.infinity.1.2 _ da.1,(M.mem_succ _ _).mpr (.inr rfl),(M.mem_succ _ _).mpr (.inl e)⟩
    obtain ⟨i,iw,ai,bi⟩ := q
    exact ⟨i,iw,(ors _ iw _).mpr ⟨_,_,(spec _ iw _).mpr ⟨aq,_,ai,da.2⟩,
      (spec _ iw _).mpr ⟨bq,_,bi,db.2⟩,rfl,ab⟩⟩

end IU13B1.Large
