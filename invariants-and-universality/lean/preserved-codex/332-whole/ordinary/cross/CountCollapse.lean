import CountChart

namespace InvariantsUniversality.CountArity.Dock
open Set Function Relation
noncomputable section

variable {B I : Type} [MeasurableSpace B] [LinearOrder I]

structure Graph (B I : Type) [MeasurableSpace B] [LinearOrder I] where
  wf : WellFounded ((· < ·) : I → I → Prop)
  arc : B → ℕ → ℕ → Prop
  links : ∀ n k, MeasurableSet {b | arc b n k}
  rooted : ∀ b n, ReflTransGen (arc b) 0 n
  ht : B × ℕ → I
  law : ∀ p i, ht p ≤ i ↔ ∀ k, arc p.1 p.2 k → ht (p.1,k) < i

namespace Graph
variable (G : Graph B I)

def below (p : B × ℕ) (k : ℕ) := G.arc p.1 p.2 k
def nxt (p : B × ℕ) (k : ℕ) := (p.1,k)

theorem fall {p : B × ℕ} {k : ℕ} (h : G.below p k) : G.ht (nxt p k) < G.ht p :=
  (G.law p _).mp le_rfl k h

theorem wfNodes : WellFounded (fun p q => G.ht p < G.ht q) := InvImage.wf G.ht G.wf

def same : (B × ℕ) → (B × ℕ) → Prop :=
  G.wfNodes.fix fun p f q =>
    (∀ k, (h : G.below p k) → ∃ l, G.below q l ∧ f (nxt p k) (G.fall h) (nxt q l)) ∧
    (∀ l, G.below q l → ∃ k, ∃ h : G.below p k, f (nxt p k) (G.fall h) (nxt q l))

theorem same_iff (p q : B × ℕ) : G.same p q ↔
    (∀ k, G.below p k → ∃ l, G.below q l ∧ G.same (nxt p k) (nxt q l)) ∧
    (∀ l, G.below q l → ∃ k, G.below p k ∧ G.same (nxt p k) (nxt q l)) := by
  unfold same
  rw [WellFounded.fix_eq]
  simp only [exists_prop]

theorem refl (p : B × ℕ) : G.same p p := by
  induction p using G.wfNodes.induction with
  | h p ih =>
    rw [G.same_iff]
    exact ⟨fun k h => ⟨k,h,ih _ (G.fall h)⟩,fun k h => ⟨k,h,ih _ (G.fall h)⟩⟩

theorem symm {p q : B × ℕ} (h : G.same p q) : G.same q p := by
  induction p using G.wfNodes.induction generalizing q with
  | h p ih =>
    rw [G.same_iff] at h ⊢
    constructor
    · intro l hl
      obtain ⟨k,hk,e⟩ := h.2 l hl
      exact ⟨k,hk,ih _ (G.fall hk) e⟩
    · intro k hk
      obtain ⟨l,hl,e⟩ := h.1 k hk
      exact ⟨l,hl,ih _ (G.fall hk) e⟩

theorem trans {p q r : B × ℕ} (h : G.same p q) (d : G.same q r) : G.same p r := by
  induction p using G.wfNodes.induction generalizing q r with
  | h p ih =>
    rw [G.same_iff] at h d ⊢
    constructor
    · intro k hk
      obtain ⟨l,hl,e⟩ := h.1 k hk
      obtain ⟨m,hm,f⟩ := d.1 l hl
      exact ⟨m,hm,ih _ (G.fall hk) e f⟩
    · intro m hm
      obtain ⟨l,hl,f⟩ := d.2 m hm
      obtain ⟨k,hk,e⟩ := h.2 l hl
      exact ⟨k,hk,ih _ (G.fall hk) e f⟩

theorem ht_eq {p q : B × ℕ} (h : G.same p q) : G.ht p = G.ht q := by
  induction p using G.wfNodes.induction generalizing q with
  | h p ih =>
    rw [G.same_iff] at h
    apply le_antisymm
    · refine (G.law _ _).mpr fun k hk => ?_
      obtain ⟨l,hl,e⟩ := h.1 k hk
      exact (ih _ (G.fall hk) e).trans_lt (G.fall hl)
    · refine (G.law _ _).mpr fun l hl => ?_
      obtain ⟨k,hk,e⟩ := h.2 l hl
      exact (ih _ (G.fall hk) e).symm.trans_lt (G.fall hk)

def kernel : Setoid (B × ℕ) := ⟨G.same,G.refl,G.symm,G.trans⟩
abbrev Node := Quotient G.kernel
def node := Quotient.mk G.kernel
def rank : G.Node → I := Quotient.lift G.ht (fun _ _ h => G.ht_eq h)
def kids (z : G.Node) := {w | ∃ p, G.node p = z ∧ ∃ k, G.below p k ∧ G.node (nxt p k) = w}

theorem eq_iff {p q : B × ℕ} : G.node p = G.node q ↔ G.same p q :=
  ⟨Quotient.exact,fun h => @Quotient.sound _ G.kernel p q h⟩

theorem mem (p : B × ℕ) (w : G.Node) : w ∈ G.kids (G.node p) ↔
    ∃ k, G.below p k ∧ G.node (nxt p k) = w := by
  constructor
  · rintro ⟨q,e,k,hk,rfl⟩
    obtain ⟨l,hl,h⟩ := ((G.same_iff q p).mp (G.eq_iff.mp e)).1 k hk
    exact ⟨l,hl,(G.eq_iff.mpr h).symm⟩
  · exact fun h => ⟨p,rfl,h⟩

theorem ext : Injective G.kids := by
  intro z w
  refine Quotient.inductionOn₂ z w fun p q => ?_
  change G.kids (G.node p) = G.kids (G.node q) → G.node p = G.node q
  intro h
  apply G.eq_iff.mpr
  rw [G.same_iff]
  constructor
  · intro k hk
    have a := (G.mem p _).mpr ⟨k,hk,rfl⟩
    rw [h] at a
    obtain ⟨l,hl,e⟩ := (G.mem q _).mp a
    exact ⟨l,hl,G.eq_iff.mp e.symm⟩
  · intro l hl
    have a := (G.mem q _).mpr ⟨l,hl,rfl⟩
    rw [← h] at a
    obtain ⟨k,hk,e⟩ := (G.mem p _).mp a
    exact ⟨k,hk,G.eq_iff.mp e⟩

theorem ranks (z : G.Node) (i : I) :
    G.rank z ≤ i ↔ ∀ w ∈ G.kids z, G.rank w < i := by
  refine Quotient.inductionOn z fun p => ?_
  change G.ht p ≤ i ↔ ∀ w ∈ G.kids (G.node p), G.rank w < i
  rw [G.law]
  constructor
  · intro h w hw
    obtain ⟨k,hk,rfl⟩ := (G.mem _ _).mp hw
    exact h k hk
  · exact fun h k hk => h _ ((G.mem _ _).mpr ⟨k,hk,rfl⟩)

theorem cover (b : B) : range (fun n => G.node (b,n)) = tree G.kids (G.node (b,0)) := by
  ext z
  constructor
  · rintro ⟨n,rfl⟩
    induction G.rooted b n with
    | refl => exact ReflTransGen.refl
    | tail _ h ih => exact ReflTransGen.tail ih ((G.mem _ _).mpr ⟨_,h,rfl⟩)
  · intro h
    change ReflTransGen (fun u v => v ∈ G.kids u) (G.node (b,0)) z at h
    induction h with
    | refl => exact ⟨0,rfl⟩
    | tail _ h ih =>
      obtain ⟨n,rfl⟩ := ih
      obtain ⟨k,_,e⟩ := (G.mem (b,n) _).mp h
      exact ⟨k,e⟩

variable {E : Setoid B} (cls : ∀ b c, E.r b c ↔ G.same (b,0) (c,0))

def host : HC (Quotient E) G.Node I where
  root := Quotient.lift (fun b => G.node (b,0)) (fun b c h => G.eq_iff.mpr ((cls b c).mp h))
  complete := by
    intro z w
    refine Quotient.inductionOn₂ z w fun b c h => ?_
    exact @Quotient.sound _ E b c ((cls b c).mpr (G.eq_iff.mp h))
  child := G.kids
  ext := G.ext
  rank := G.rank
  ranks := G.ranks
  small := by
    intro z
    refine Quotient.inductionOn z fun b => ?_
    change (tree G.kids (G.node (b,0))).Countable
    rw [← G.cover]
    exact countable_range _

def chart : Chart (G.host cls) (Quotient.mk E) where
  v b n := G.node (b,n)
  cover := G.cover
  arc := G.arc
  link := G.links
  children b n := G.mem (b,n)

def le (i : I) (b c : B) :=
  ∀ n, G.ht (b,n) = i → ∃ m, G.same (b,n) (c,m)

theorem subset (i : I) (b c : B) :
    (G.host cls).L i (Quotient.mk E b) ⊆ (G.host cls).L i (Quotient.mk E c) ↔ G.le i b c := by
  change {z | z ∈ tree G.kids (G.node (b,0)) ∧ G.rank z = i} ⊆
    {z | z ∈ tree G.kids (G.node (c,0)) ∧ G.rank z = i} ↔ _
  rw [← G.cover,← G.cover]
  constructor
  · intro h n hn
    obtain ⟨m,e⟩ := (h (show G.node (b,n) ∈ {z | z ∈ range (fun k => G.node (b,k)) ∧
      G.rank z = i} from ⟨⟨n,rfl⟩,hn⟩)).1
    exact ⟨m,G.eq_iff.mp e.symm⟩
  · rintro h _ ⟨⟨n,rfl⟩,hn⟩
    obtain ⟨m,e⟩ := h n hn
    exact ⟨⟨m,(G.eq_iff.mpr e).symm⟩,hn⟩

theorem layers (i : I) (b c : B) :
    (G.host cls).L i (Quotient.mk E b) = (G.host cls).L i (Quotient.mk E c) ↔
      G.le i b c ∧ G.le i c b := by
  rw [Set.Subset.antisymm_iff,G.subset cls,G.subset cls]

theorem edge (b c : B) :
    (G.host cls).edge (Quotient.mk E b) (Quotient.mk E c) ↔
      ¬ E.r b c ∧ ∃ i, (¬ (G.le i b c ∧ G.le i c b) ∧
        ∀ j < i, G.le j b c ∧ G.le j c b) ∧ (G.le i b c ∨ G.le i c b) := by
  have r : Quotient.mk E b = Quotient.mk E c ↔ E.r b c :=
    ⟨Quotient.exact,fun h => @Quotient.sound _ E b c h⟩
  simp only [HC.edge,HC.first,ne_eq,r,G.layers cls,G.subset cls]

theorem actual [Countable I] :
    (G.host cls).Reader (Quotient.mk E) ∧ (G.host cls).subTests (Quotient.mk E) ∧
    ∀ c, Copy (Quotient.mk E) c → ∀ i,
      MeasurableSet {p : Names × Names |
        (G.host cls).L i (c (x p.1)) = (G.host cls).L i (c (x p.2))} :=
  ⟨(G.chart cls).reader G.wf,(G.chart cls).tests G.wf,
    fun _ h => (G.chart cls).pulled G.wf h⟩

end Graph
end
end InvariantsUniversality.CountArity.Dock
