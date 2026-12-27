import PartitionWidth1794

/-! Compare a well-ordered subset with an ordinal by the union of all
bounded partial matches. The matching graph will be an internal set. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

def Before (L x y : Obj.{u}) := pairSet x y ∈ L

structure Arrangement (S L : Obj.{u}) : Prop where
  linear : ∀ x ∈ S, ∀ y ∈ S, Before L x y ∨ x.Equiv y ∨ Before L y x
  least : ∀ f : Obj.{u} → Prop, (∃ x ∈ S, f x) →
    ∃ x ∈ S, f x ∧ ∀ y ∈ S, Before L y x → ¬f y

theorem Ground.ordinal_order (d : Ground V) (hk : K ∈ V) (ord : OrdinalDomain K) :
    ∃ L ∈ V, (∀ x ∈ K, ∀ y ∈ K, Before L x y ↔ x ∈ y) ∧ Arrangement K L := by
  have fm : Binary V (fun x y => x ∈ y) := by unfold Binary; ground_formula
  obtain ⟨L,hl,_,m⟩ := d.relation hk hk _ fm (fun _ _ _ _ h t =>
    ((PSet.Mem.congr_left h).trans (PSet.Mem.congr_right t)).mp)
  refine ⟨_,hl,m,fun x hx y hy => ?_,?_⟩
  · unfold Before
    rw [m x hx y hy,m y hy x hx]
    exact ord.linear x hx y hy
  · intro f h
    obtain ⟨x,⟨hx,t⟩,r⟩ := PSet.mem_wf.has_min {x : Obj.{u} | x ∈ K ∧ f x} h
    exact ⟨x,hx,t,fun y hy l e => r y ⟨hy,e⟩ ((m _ hy _ hx).mp l)⟩

theorem Arrangement.restrict {L : Obj.{u}} (h : Arrangement S L) (u : Y ⊆ S) :
    Arrangement Y L := by
  have v := PSet.subset_iff.mp u
  refine ⟨fun _ hx _ hy => h.linear _ (v hx) _ (v hy),fun f hf => ?_⟩
  obtain ⟨_,hx,t⟩ := hf
  obtain ⟨_,_,⟨hy,s⟩,r⟩ := h.least (fun x => x ∈ Y ∧ f x) ⟨_,v hx,hx,t⟩
  exact ⟨_,hy,s,fun _ hz le a => r _ (v hz) le ⟨hz,a⟩⟩

variable {L : Obj.{u}}

def Stage (S L F x i : Obj.{u}) :=
  (∀ y ∈ S, Before L y x → ∃ j ∈ i, pairSet y j ∈ F) ∧
  ∀ j ∈ i, ∃ y ∈ S, Before L y x ∧ pairSet y j ∈ F

def Matching (S L M F : Obj.{u}) :=
  ∀ x ∈ S, ∀ i ∈ M, pairSet x i ∈ F → Stage S L F x i

def Ranks (S L M H x i : Obj.{u}) :=
  ∃ F ∈ H, Matching S L M F ∧ pairSet x i ∈ F

theorem Stage.mono (h : Stage S L F x i) (le : F ⊆ T) : Stage S L T x i := by
  have m := PSet.subset_iff.mp le
  constructor
  · intro y hy hyx
    obtain ⟨_,hj,e'⟩ := h.1 _ hy hyx
    exact ⟨_,hj,m e'⟩
  · intro j hj
    obtain ⟨_,hy,l,e'⟩ := h.2 _ hj
    exact ⟨_,hy,l,m e'⟩

theorem Matching.single (h : Matching S L M F) (l : Arrangement S L)
    (d : OrdinalDomain M) : SingleOn S M F := by
  intro x hx i hi j hj xi xj
  by_contra ne
  let f (a : Obj.{u}) := ∃ i ∈ M, ∃ j ∈ M, pairSet a i ∈ F ∧ pairSet a j ∈ F ∧ ¬i.Equiv j
  obtain ⟨a,ha,⟨b,hb,c,hc,ab,ac,bc⟩,min'⟩ := l.least f ⟨x,hx,i,hi,j,hj,xi,xj,ne⟩
  have aux (u v) (hu : u ∈ M) (hv : v ∈ M) (au : pairSet a u ∈ F)
      (av : pairSet a v ∈ F) (uv : u ∈ v) : False := by
    obtain ⟨y,hy,ya,yu⟩ := (h _ ha _ hv av).2 _ uv
    obtain ⟨w,wu,yw⟩ := (h _ ha _ hu au).1 _ hy ya
    refine min' _ hy ya ⟨_,hu,_,d.trans hu wu,yu,yw,fun e' => ?_⟩
    exact PSet.mem_wf.irrefl.irrefl u ((PSet.Mem.congr_left e').mpr wu)
  rcases d.linear b hb c hc with v|v|v
  · exact aux _ _ hb hc ab ac v
  · exact bc v
  · exact aux _ _ hc hb ac ab v

theorem Matching.inverse (h : Matching S L M F) (l : Arrangement S L)
    (d : OrdinalDomain M) (hi : i ∈ M) (hx : x ∈ S) (hy : y ∈ S)
    (xi : pairSet x i ∈ F) (yi : pairSet y i ∈ F) : x.Equiv y := by
  have aux (x y) (hx : x ∈ S) (hy : y ∈ S) (xi : pairSet x i ∈ F)
      (yi : pairSet y i ∈ F) (xy : Before L x y) : False := by
    obtain ⟨_,ji,xj⟩ := (h _ hy _ hi yi).1 _ hx xy
    have e' := h.single l d _ hx _ hi _ (d.trans hi ji) xi xj
    exact PSet.mem_wf.irrefl.irrefl i ((PSet.Mem.congr_left e').mpr ji)
  rcases l.linear x hx y hy with c|c|c
  · exact (aux _ _ hx hy xi yi c).elim
  · exact c
  · exact (aux _ _ hy hx yi xi c).elim

end IU1794.Extension.Internal.Ordinary.Total
end
