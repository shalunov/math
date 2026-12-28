import IU11121RowsLocalAgreement
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def UnionClosed (V : ZFCModel.{0}) (b D : V.obj) :=
  V.sub D b ∧ V.mem V.empty D ∧ ∀ f a, V.Map f V.omega D → UnionSeq V.toSets f a → V.mem a D

theorem closed_cup (cl : UnionClosed V b D) (ma : V.mem a D) (me : V.mem e D)
    (un : UnionOf V.toSets a e t) : V.mem t D := by
  obtain ⟨f,mf,init,rest⟩ := IU11122.first_then_constant ma me
  apply cl.2.2 _ _ mf
  intro z
  rw [un]
  have m0 := V.laws.infinity.1.1
  constructor
  · rintro (m|m)
    · exact ⟨_,m0,by rw [init];exact m⟩
    exact ⟨_,V.laws.infinity.1.2 _ m0,by rw [rest _ (V.laws.infinity.1.2 _ m0) (V.succ_ne _)];exact m⟩
  rintro ⟨n,mn,hit⟩
  by_cases eq : n = V.empty
  · rw [eq,init] at hit
    exact .inl hit
  rw [rest _ mn eq] at hit
  exact .inr hit

theorem maximal_event (p : Probability V.toSets i b μ) (cl : UnionClosed V b D) :
    ∃ r, V.mem r D ∧ ∀ a, V.mem a D → V.sub (V.app μ a) (V.app μ r) := by
  obtain ⟨Q,f,rq,mf,of'⟩ := IU11122.ratio_codes V
  obtain ⟨_,mm⟩ := p.2.1
  obtain ⟨T,hT⟩ := V.relate V.omega D (push f (push μ (V.env D)))
    (fun s => ∃ q v, V.atPair (s 2) (s 0) q ∧ V.atPair (s 3) (s 1) v ∧
      ∀ a u, V.mem a (s 4) → V.atPair (s 3) a u → V.mem q u → V.mem q v) (by int16410)
  obtain ⟨g,mg,read⟩ := select hT (by
    intro n mn
    by_cases ex : ∃ a, V.mem a D ∧ V.mem (V.app f n) (V.app μ a)
    · obtain ⟨a,ma,m⟩ := ex
      exact ⟨_,ma,_,_,(mf.2 _ mn).2,(mm.2 _ (cl.1 _ ma)).2,fun _ _ _ _ _ => m⟩
    refine ⟨_,cl.2.1,_,_,(mf.2 _ mn).2,(mm.2 _ (cl.1 _ cl.2.1)).2,?_⟩
    intro a u ma h m
    exact (ex ⟨a,ma,by rw [map_at mm h];exact m⟩).elim)
  obtain ⟨r,mr,un⟩ := union_event p.1 (codomain mg cl.1)
  refine ⟨_,cl.2.2 _ _ mg un,?_⟩
  intro a ma q hit
  obtain ⟨n,mn,rfl⟩ := of' _ ((rq _).mpr (((p.2.2.1 _ (cl.1 _ ma)).2.1 _ hit).1))
  obtain ⟨Q',v,h,k,all⟩ := read n mn
  change V.atPair f n Q' at h
  change V.atPair μ (V.app g n) v at k
  rw [map_at mf h] at hit ⊢
  apply IU11122.measure_mono p (cl.1 _ (mg.2 _ mn).1) mr (fun z m => (un _).mpr ⟨_,mn,m⟩)
  rw [map_at mm k]
  exact all _ _ ma (mm.2 _ (cl.1 _ ma)).2 hit

theorem maximal_off (p : Probability V.toSets i b μ) (cl : UnionClosed V b D)
    (mr : V.mem r D) (top : ∀ a, V.mem a D → V.sub (V.app μ a) (V.app μ r))
    (me : V.mem e D) (dis : Disjoint V.toSets e r) : V.app μ e = V.empty := by
  obtain ⟨s,un⟩ := union_set V r e
  have ms := closed_cup cl mr me un
  have sub : V.sub r s := fun _ m => (un _).mpr (.inl m)
  have eq := sub_eq (V := V) (IU11122.measure_mono p (cl.1 _ mr) (cl.1 _ ms) sub) (top _ ms)
  apply quiet_step p (cl.1 _ mr) (cl.1 _ ms) sub eq
  intro z
  rw [un]
  exact ⟨fun m => ⟨.inr m,dis _ m⟩,fun h => h.1.resolve_left h.2⟩

end
end IU11121.Spectra.FreshRows
