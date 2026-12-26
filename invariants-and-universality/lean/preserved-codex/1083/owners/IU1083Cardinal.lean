import IU1083Product

/-!
No Cohen condition needs an external cardinal label. Its own word code is
a natural number. In the ground a collapse from b can therefore be
covered by one indexed by b × words. The argument uses the rank of names
and membership decisions for ordered pairs, for arbitrary ordinal indices.
-/
noncomputable section
namespace IU1083

open IU1082 IUActualGroundForcing ZFSet MeasureTheory PiNat
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical

variable {M N : Z} {c d : Cantor}

theorem val_bound (B : Base M) (x : Cantor) (τ : Z) :
    (val B.P (branch x) τ).rank ≤ τ.rank := by
  apply rank_le_iff.mpr
  intro z hz
  obtain ⟨σ,p,h,_,rfl⟩ := (mem_val B.P (branch x) _ _).mp hz
  exact (val_bound B x σ).trans_lt (child_rank h)
termination_by τ.rank
decreasing_by exact child_rank h

theorem sameOrd (B : Base M) (hc : Cohen M c)
    (rank : ∀ x ∈ M, x.rank.toZFSet ∈ M) (a : Z) (ha : a.IsOrdinal) :
    a ∈ M ↔ a ∈ B.ext c := by
  refine ⟨fun h => ground_subset_extension B.P (B.model.checkFragment B.P) (hc.generic B) h,?_⟩
  intro h
  obtain ⟨τ,hτ,_,e⟩ := (mem_extension B.P (branch c) a).mp h
  have le : a.rank ≤ τ.rank := e.symm ▸ val_bound B c τ
  rw [← ha.toZFSet_rank_eq]
  rcases le.eq_or_lt with k | k
  · rw [k]; exact rank τ hτ
  · exact B.P.down (rank τ hτ) (Ordinal.toZFSet_mem_toZFSet_iff.mpr k)


/-- Internal enumeration of any ground antichain, in fact of any ground
subfamily of the actual carrier. -/
def diagonal (A : Z) := (graph nat).sep fun p => ∃ x ∈ A, p = pair x x

theorem ccc (A : Z) (hA : A ⊆ words) (h : diagonal A ∈ M) : Counted M A := by
  refine ⟨diagonal A,h,?_⟩
  constructor
  · intro e he
    obtain ⟨_,x,hx,rfl⟩ := mem_sep.mp he
    obtain ⟨w,rfl⟩ := mem_range.mp (hA hx)
    exact ⟨_,hx,Encodable.encode w,rfl⟩
  · intro x hx
    obtain ⟨s,rfl⟩ := mem_range.mp (hA hx)
    exact ⟨Encodable.encode s,mem_sep.mpr ⟨mem_range.mpr ⟨Encodable.encode s,rfl⟩,_,hx,rfl⟩⟩
  · intro n x y h k
    obtain ⟨_,_,e⟩ := (mem_sep.mp h).2
    obtain ⟨_,_,f⟩ := (mem_sep.mp k).2
    obtain ⟨rfl,r⟩ := pair_inj.mp e
    obtain ⟨rfl,s⟩ := pair_inj.mp f
    exact r.symm.trans s

theorem infinite_source {a b f : Z} (ha : a.IsOrdinal) (hb : b ∈ a) (h : Covers a b f) :
    Infinite (↥b) := by
  have k : ∀ x : ↥a, ∃ y : ↥b, pair x.val y.val ∈ f := by
    intro x
    obtain ⟨y,hy,t⟩ := h.onto _ x.property
    exact ⟨⟨y,hy⟩,t⟩
  choose g hg using k
  have inj : Function.Injective g := by
    intro x z e
    exact Subtype.ext (h.single _ x.property _ z.property _ (g z).property (e ▸ hg x) (hg z))
  let i : ↥b → ↥a := fun y => ⟨y.val,ha.subset_of_mem hb y.property⟩
  refine ⟨fun fin => ?_⟩
  have ii : Function.Injective i := fun _ _ e => Subtype.ext (congrArg (fun y : ↥a => y.val) e)
  obtain ⟨y,hy⟩ := Finite.surjective_of_injective (inj.comp ii) (g ⟨b,hb⟩)
  have e : y.val = b := congrArg Subtype.val (inj hy)
  have hyb := y.property
  rw [e] at hyb
  exact mem_irrefl b hyb

namespace Size
open IU1082.RandomOrdinal.Formula

def decisions (M a τ x i : Z) : Z := words.sep (decision M words order a τ x i)

/-- A single ground separation on a × b using a ground enumeration J
of b × words. No filter occurs in this definition. -/
def compressed (M J a b τ : Z) : Z := pairSep (fun x y =>
  ∃ i ∈ b, ∃ p ∈ words, pair (pair i p) y ∈ J ∧
    RandomOrdinal.Formula.test M words order τ x i p ∧ clear M words order a τ x i p) a b

structure Arithmetic (M : Z) : Prop where
  rank : ∀ x ∈ M, x.rank.toZFSet ∈ M
  diag : ∀ A ∈ M, diagonal A ∈ M
  absorb : ∀ b ∈ M, b.IsOrdinal → Infinite (↥b) →
    ∀ S ∈ M, Counted M S → ∃ J ∈ M, Covers (prod b S) b J
  decide : ∀ a ∈ M, ∀ τ ∈ M, ∀ x ∈ M, ∀ i ∈ M, decisions M a τ x i ∈ M
  separate : ∀ J ∈ M, ∀ a ∈ M, ∀ b ∈ M, ∀ τ ∈ M, compressed M J a b τ ∈ M

variable (B : Base M) {a τ x i : Z}

theorem pair_read (hc : Cohen M c) (hτ : τ ∈ M) (hx : x ∈ M) (hi : i ∈ M) :
    pair x i ∈ val B.P (branch c) τ ↔
      ∃ p ∈ branch c, RandomOrdinal.Formula.test M words order τ x i p.val := by
  have chk := B.model.checkFragment B.P
  have hxi := chk.pair hx hi
  have hn := checkName_mem B.P chk hxi
  have hg := hc.generic B
  have h := ground_atomic_mem B.P B.model hg hn hτ
  rw [val_check B.P hg] at h
  rw [h]
  constructor
  · rintro ⟨p,hp,e⟩
    obtain ⟨F,hF,k⟩ := checkGraph B.P chk hxi
    exact ⟨p,hp,_,p.property,B.P.refl p,F,hF,k.1,_,hn,
      CheckFormula.canonical B.P chk.toGroundBase k,
      (DecisionFormula.member_iff B.P (B.model.eqFragment B.P) p hn hτ).mpr e⟩
  · rintro ⟨p,hp,q,hq,hpq,F,_,k,w,hw,he,hm⟩
    have t := (DecisionFormula.member_iff B.P (B.model.eqFragment B.P) ⟨q,hq⟩ hw hτ).mp hm
    rw [CheckFormula.value_eq B.P chk.toGroundBase k he] at t
    exact ⟨⟨q,hq⟩,hg.upward hp hpq,t⟩

theorem compress {b J : Z} (A : Arithmetic M) (hc : Cohen M c)
    (ha : a ∈ M) (hb : b ∈ M) (hτ : τ ∈ M)
    (cover : Covers a b (val B.P (branch c) τ)) (hJ : Covers (prod b words) b J) :
    Covers a b (compressed M J a b τ) := by
  constructor
  · intro x hx
    obtain ⟨i,hi,hxi⟩ := cover.onto x hx
    have hiM := B.P.down hb hi
    have hxM := B.P.down ha hx
    have hg := hc.generic B
    obtain ⟨r,hr,he⟩ := (pair_read B hc hτ hxM hiM).mp hxi
    obtain ⟨p,hp,hdec⟩ := hg.meets (A.decide _ ha _ hτ _ hxM _ hiM)
      (fun _ h => (mem_sep.mp h).1) (by
        intro s
        by_cases h : ∃ q ∈ words, pair q s.val ∈ order ∧ other M words order a τ x i q
        · obtain ⟨q,hq,k,t⟩ := h
          exact ⟨⟨q,hq⟩,k,mem_sep.mpr ⟨hq,.inl t⟩⟩
        · exact ⟨s,B.P.refl s,mem_sep.mpr
            ⟨s.property,.inr (fun q hq k t => h ⟨q,hq,k,t⟩)⟩⟩)
    rcases (mem_sep.mp hdec).2 with ⟨y,hy,ne,t⟩ | k
    · exact (ne (cover.single y hy x hx i hi ((pair_read B hc hτ (B.P.down ha hy) hiM).mpr
        ⟨p,hp,t⟩) hxi)).elim
    obtain ⟨q,_,hqr,hqp⟩ := hg.directed hr hp
    obtain ⟨y,hy,e⟩ := hJ.onto _ (pair_mem_prod.mpr ⟨hi,q.property⟩)
    refine ⟨y,hy,mem_pairSep.mpr ⟨_,hx,_,hy,rfl,i,hi,_,q.property,e,?_,?_⟩⟩
    · obtain ⟨s,hs,k,t⟩ := he
      exact ⟨_,hs,B.P.trans (r := ⟨s,hs⟩) hqr k,t⟩
    · exact fun t ht h => k t ht (B.P.trans (p := ⟨t,ht⟩) h hqp)
  · intro x hx z hz y hy h k
    obtain ⟨_,_,_,_,ex,i,hi,p,hp,ei,_,clear'⟩ := mem_pairSep.mp h
    obtain ⟨_,_,_,_,ez,j,hj,q,hq,ej,t,_⟩ := mem_pairSep.mp k
    obtain ⟨rfl,rfl⟩ := pair_inj.mp ex
    obtain ⟨rfl,rfl⟩ := pair_inj.mp ez
    obtain ⟨rfl,rfl⟩ := pair_inj.mp (hJ.single _ (pair_mem_prod.mpr ⟨hi,hp⟩) _
      (pair_mem_prod.mpr ⟨hj,hq⟩) _ hy ei ej)
    exact by_contra fun ne => clear' _ hp (B.P.refl ⟨_,hp⟩) ⟨_,hz,Ne.symm ne,t⟩

theorem preserve (A : Arithmetic M) (hc : Cohen M c) : SameStructure M (B.ext c) := by
  have o := sameOrd B hc A.rank
  have sub := ground_subset_extension B.P (B.model.checkFragment B.P) (hc.generic B)
  refine ⟨o,fun a => ⟨?_,?_⟩⟩
  · rintro ⟨ha,ord,large⟩
    refine ⟨sub ha,ord,fun b hb => ?_⟩
    rintro ⟨f,hf,cover⟩
    obtain ⟨τ,hτ,_,rfl⟩ := (mem_extension B.P (branch c) _).mp hf
    have hbm := B.P.down ha hb
    obtain ⟨J,hJ,k⟩ := A.absorb b hbm (ord.mem hb) (infinite_source ord hb cover)
      _ B.nodes_in (ccc words (fun _ h => h) (A.diag _ B.nodes_in))
    exact large b hb ⟨_,A.separate J hJ a ha b hbm τ hτ,compress B A hc ha hbm hτ cover k⟩
  · rintro ⟨ha,ord,large⟩
    exact ⟨(o a ord).mpr ha,ord,fun b hb ⟨f,hf,k⟩ => large b hb ⟨f,sub hf,k⟩⟩

end Size

end IU1083
