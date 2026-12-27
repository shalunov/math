import IU11122PairBorel

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

def Symbols (V : ZFCModel.{0}) (k S z : V.obj) :=
  (∀ x, V.mem x S ↔ SignedCut V x) ∧ V.Map z k S ∧ V.InjOn z k

def RowsAt (V : ZFCModel.{0}) (k S z l h : V.obj) :=
  V.Map h V.omega S ∧
  ((k = V.empty ∧ l = V.empty ∧ ∀ n, V.mem n V.omega → ZeroCut V (V.app h n)) ∨
   (V.Map l V.omega k ∧ ∀ n, V.mem n V.omega → V.app h n = V.app z (V.app l n)))

theorem repeat_value (X : V.obj) (my : V.mem y Y) :
    ∃ f, V.Map f X Y ∧ ∀ i, V.mem i X → V.app f i = y := by
  obtain ⟨r,hr⟩ := V.relate X Y (V.env y) (fun t => t 1 = t 2) (by int16410)
  exact select hr (fun _ _ => ⟨y,my,rfl⟩)

theorem original_roster (cm : CodeMap V k X J L T W B C) (mi : V.mem i X) :
    ∃ l r s, V.app W i = V.ordered (V.app C i) (V.ordered l r) ∧ Roster V k s l := by
  obtain ⟨⟨_,s,_,_,_,_,_,_,_,_,_,l,r,u,_,eq,ser⟩,a,ea⟩ := cm.2.2.2 i mi
  have ec := (ordered_inj (M := V) (eq.symm.trans ea)).1
  subst u
  exact ⟨l,r,s,eq,ser.1.1⟩

theorem collect_symbols (cm : CodeMap V k X J L T W B C) (sz : Symbols V k S z) :
    ∃ Y M, V.Map M X Y ∧ (∀ h, V.mem h Y ↔ V.Map h V.omega S) ∧
    ∀ i, V.mem i X → ∀ a l r, V.app W i = V.ordered a (V.ordered l r) →
      RowsAt V k S z l (V.app M i) := by
  obtain ⟨Y,hy⟩ := V.map_space V.omega S
  obtain ⟨_,mw⟩ := cm.1
  by_cases ek : k = V.empty
  · obtain ⟨I,a,hi,_,ha⟩ := make_interval V
    obtain ⟨_,_,g,iso⟩ := signed_maps hi
    obtain ⟨cx,hz,_⟩ := iso.middle ha
    obtain ⟨h,mh,eh⟩ := repeat_value V.omega ((sz.1 _).mpr cx)
    obtain ⟨M,mm,em⟩ := repeat_value X ((hy _).mpr mh)
    refine ⟨Y,M,mm,hy,fun i mi a l r eq => ?_⟩
    obtain ⟨l',_,_,eq',rs⟩ := original_roster cm mi
    obtain rfl := (ordered_inj (M := V) (ordered_inj (M := V) (eq.symm.trans eq')).2).1
    rw [em _ mi]
    rcases rs with h0|ml
    · exact ⟨mh,.inl ⟨ek,h0.2.2,fun n mn => by rw [eh _ mn]; exact hz⟩⟩
    rw [ek] at ml
    exact (V.laws.empty_spec _ (ml.2 _ V.laws.infinity.1.1).1).elim
  obtain ⟨R,hr⟩ := V.relate X Y (push W (V.env z)) (fun t =>
    ∃ w a b l r, V.atPair (t 2) (t 0) w ∧ w = V.ordered a b ∧ b = V.ordered l r ∧
      ∀ n u x, V.atPair l n u → V.atPair (t 3) u x → V.atPair (t 1) n x) (by int16410)
  obtain ⟨M,mm,sel⟩ := select hr (by
    intro i mi
    obtain ⟨l,r,s,eq,rs⟩ := original_roster cm mi
    have ml := rs.resolve_left (fun h => ek h.1)
    obtain ⟨h,mh,eh⟩ := compose_internal ml sz.2.1
    refine ⟨h,(hy h).mpr mh,_,_,_,l,r,(mw.2 _ mi).2,eq,rfl,?_⟩
    intro n u x nu ux
    have mn := (pair_domain ml nu).1
    rw [← map_at sz.2.1 ux,← map_at ml nu,← eh _ mn]
    exact (mh.2 _ mn).2)
  refine ⟨Y,M,mm,hy,fun i mi a l r eq => ?_⟩
  obtain ⟨l',_,_,eq',rs⟩ := original_roster cm mi
  obtain rfl := (ordered_inj (M := V) (ordered_inj (M := V) (eq.symm.trans eq')).2).1
  have ml := rs.resolve_left (fun h => ek h.1)
  obtain ⟨_,_,_,_,_,iw,rfl,rfl,act⟩ := sel i mi
  have ew := map_at mw iw
  obtain rfl := (ordered_inj (M := V) (ordered_inj (M := V) (eq.symm.trans ew)).2).1
  have mh := (hy _).mp (mm.2 _ mi).1
  exact ⟨mh,.inr ⟨ml,fun n mn => map_at mh
    (act _ _ _ (ml.2 _ mn).2 (sz.2.1.2 _ (ml.2 _ mn).1).2)⟩⟩

end
end IU11122
