import IU885Games
import IU822FairExistence

/-! The donor probability and binary chart on the original carrier. -/
namespace InvariantsUniversality.Internal884.Q885.Transfer
open ZF InvariantsUniversality.Internal884.Bind
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {x y r s i n b f c u v : M}
scoped instance lawStructure (M : Type u) [lang.Structure M] [ZF M] : IU845.L.Structure M :=
  IU851.Join.membership845 (model M)

theorem donor_exists (ad : AD M) : ∃ μ : M, IU822Internal.fairCoin μ := by
  let _ : Nonempty M := ⟨∅ₘ⟩
  exact IU822Internal.zf_ad_fairCoin_exists (zf822 M) (ad822 ad)

theorem bit_spec (i : M) : i ∈ₘ num 2 ↔ i = ∅ₘ ∨ i = num 1 := by
  change i ∈ₘ succ (succ ∅ₘ) ↔ i = ∅ₘ ∨ i = succ ∅ₘ
  rw [mem_succ,mem_succ,or_iff_right (zero i)]

theorem bits822 : IU822Internal.isTwo (num 2 : M) := by
  intro a
  refine (bit_spec a).trans ?_
  constructor
  · rintro (rfl|rfl)
    · exact .inl zero
    · exact .inr ⟨_,zero,mem_succ _⟩
  · rintro (h|⟨e,h,k⟩)
    · exact .inl (IU822Internal.zf_zero_unique (zf822 M) h zero)
    · obtain rfl := IU822Internal.zf_zero_unique (zf822 M) h zero
      exact .inr (succ_eq k)

theorem binary822 : IU822Internal.binary s ↔ MapOn s ωₘ (num 2) := by
  refine ⟨?_,fun h => ⟨_,_,omega822,bits822,graph822.mpr h⟩⟩
  rintro ⟨w,t,h,k,g⟩
  obtain rfl := IU822Internal.zf_omega_unique (zf822 M) h omega822
  have e : t = num 2 := ZF.ext fun a => (k a).trans (bits822 a).symm
  subst t
  exact graph822.mp g

def Mark (r i b : M) := i ∈ₘ r ∧ b = num 1 ∨ ¬ i ∈ₘ r ∧ b = ∅ₘ
def Writes (r s : M) := ∀ i b, edge s i b ↔ i ∈ₘ ωₘ ∧ Mark r i b

theorem mark_exists (r : M) : ∃ s, IU822Internal.binary s ∧ Writes r s := by
  obtain ⟨s,h,e⟩ := graph_of (a:=ωₘ) (b:=num 2) (Mark r) (by iu884_formula)
    (by
      intro i _
      by_cases h : i ∈ₘ r
      · exact ⟨_,(bit_spec _).mpr (.inr rfl),.inl ⟨h,rfl⟩⟩
      · exact ⟨_,(bit_spec _).mpr (.inl rfl),.inr ⟨h,rfl⟩⟩)
    (by
      rintro i _ y z (⟨p,rfl⟩|⟨p,rfl⟩) (⟨q,rfl⟩|⟨q,rfl⟩)
      · rfl
      · exact (q p).elim
      · exact (p q).elim
      · rfl)
  exact ⟨s,binary822.mpr h,e⟩

theorem Writes.unique (a : Writes r s) (b : Writes r x) (hs : IU822Internal.binary s)
    (hx : IU822Internal.binary x) : s = x := by
  have step {u v : M} (h : IU822Internal.binary u) (hu : Writes r u)
      (hv : Writes r v) : Sub u v := by
    intro p hp
    obtain ⟨i,j,_,_,k⟩ := (binary822.mp h).1 _ hp
    obtain rfl := op_spec.mp k
    exact edge_iff.mp ((hv i j).mpr ((hu i j).mp (edge_iff.mpr hp)))
  exact sub_antisymm (step hs a b) (step hx b a)

theorem Writes.read (a : Writes r s) (hi : i ∈ₘ ωₘ) :
    edge s i (num 1) ↔ i ∈ₘ r := by
  rw [a,and_iff_right hi]
  exact ⟨fun h => h.elim And.left fun k => (succ_ne_zero ∅ₘ k.2).elim,
    fun h => .inl ⟨h,rfl⟩⟩

theorem read_back (h : IU822Internal.binary s) : ∃ r, Tape r ∧ Writes r s := by
  obtain ⟨r,e⟩ := separation ωₘ (fun i => edge s i (num 1)) (by iu884_formula)
  have g := binary822.mp h
  refine ⟨r,fun i a => ((e i).mp a).1,fun i j => ⟨fun a => ?_,?_⟩⟩
  · obtain ⟨t,b⟩ := g.val a
    refine ⟨t,?_⟩
    rcases (bit_spec _).mp b with rfl|rfl
    · exact .inr ⟨fun x => succ_ne_zero _ (g.2.2 _ _ _ ((e _).mp x).2 a),rfl⟩
    · exact .inl ⟨(e _).mpr ⟨t,a⟩,rfl⟩
  · rintro ⟨t,⟨a,rfl⟩|⟨a,rfl⟩⟩
    · exact ((e _).mp a).2
    obtain ⟨b,k⟩ := g.2.1 i t
    rcases (bit_spec _).mp (g.val k).2 with rfl|rfl
    · exact k
    · exact (a ((e _).mpr ⟨t,k⟩)).elim

structure BinaryChart (c f : M) : Prop where
  carrier : ∀ x, x ∈ₘ c ↔ IU822Internal.binary x
  bij : Bijection f (power ωₘ) c
  digit : ∀ {r s}, edge f r s → Writes r s

set_option maxHeartbeats 1500000 in
theorem chart_exists (M : Type u) [lang.Structure M] [ZF M] : ∃ c f : M, BinaryChart c f := by
  obtain ⟨c,k⟩ := IU822Internal.zf_binaryCarrier (zf822 M)
  obtain ⟨f,g,p⟩ := graph_of (a:=power ωₘ) (b:=c) (fun x y => y ∈ₘ c ∧ Writes x y)
    (by iu884_formula)
    (by
      intro x _
      obtain ⟨y,t,w⟩ := mark_exists x
      exact ⟨y,(k _).mpr t,(k _).mpr t,w⟩)
    (fun _ _ _ _ a b => a.2.unique b.2 ((k _).mp a.1) ((k _).mp b.1))
  have d {r s : M} (e : edge f r s) : Writes r s := ((p _ _).mp e).2.2
  refine ⟨c,f,k,⟨g,?_,?_⟩,d⟩
  · intro x y z a b
    apply ZF.ext
    intro i
    by_cases t : i ∈ₘ ωₘ
    · exact ((d a).read t).symm.trans ((d b).read t)
    · exact iff_of_false (fun j => t (power_spec.mp (g.val a).1 i j))
        (fun j => t (power_spec.mp (g.val b).1 i j))
  · intro z a
    obtain ⟨x,h,w⟩ := read_back ((k _).mp a)
    exact ⟨x,(p _ _).mpr ⟨power_spec.mpr h,a,w⟩⟩

theorem BinaryChart.match_iff (g : BinaryChart c f) (a : edge f r s) (b : edge f x y)
    (hn : n ∈ₘ ωₘ) :
    IU845.MatchBits n r x ↔ IU822Internal.DiagProb.agrees s y n := by
  constructor
  · intro h i hi z
    rw [app822,app822,g.digit a,g.digit b]
    unfold Mark
    rw [show i ∈ₘ r ↔ i ∈ₘ x from h i hi]
  · intro h i hi
    have t := nat_sub _ hn _ hi
    exact ((g.digit a).read t).symm.trans
      ((app822.symm.trans ((h i hi _).trans app822)).trans ((g.digit b).read t))
end InvariantsUniversality.Internal884.Q885.Transfer
