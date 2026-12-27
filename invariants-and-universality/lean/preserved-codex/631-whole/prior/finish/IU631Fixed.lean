import IU631Charts
import IU632Witness
open IU823 IU631
open IU823FO (Model)
open IU631FO (Iso)
open ZFSet (pair)
open InvariantsUniversality.Chapter6
noncomputable section
namespace IU631Final
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
universe u v w
variable {M : Model.{u}} {L : U} {Z : TransitiveZF L}
variable {α : Type v} {β : Type w} {A : Box Z α} {B : Box Z β}
variable {κ : Ordinal.{0}} {h : κ.toZFSet ∈ L} {n : ℕ}


open InternalJ
variable (I : Iso M Z)
theorem classOut (r : IU823FO.Real M) :
    I.out (InternalJ.cls r) = IU631.cls (I.projectReal r) := by
  rw [← I.quotient]
  apply congrArg I.out
  apply M.ext
  intro t
  rw [mem_cls,IU631FO.clsSpec]
  constructor
  · intro h
    let y : IU823FO.Real M := ⟨t,(M.power_spec _ _).mp h.1⟩
    refine ⟨y,rfl,(InternalJ.cls_eq r y).mp ?_⟩
    apply M.ext
    obtain ⟨n,k,m⟩ := h.2
    have e : InternalJ.cls r = InternalJ.cls y :=
      (InternalJ.cls_eq r y).mpr ⟨⟨n,k⟩,fun i hi =>
        (bits_iff _ _ _).mpr (m _ i.ok (IU823FO.nlt hi))⟩
    rw [e]
    exact fun _ => Iff.rfl
  · rintro ⟨y,rfl,h⟩
    rw [← mem_cls,(InternalJ.cls_eq r y).mpr h]
    exact cls_self y

def qc (x : QuotM L) : M.obj := I.inn ((Q Z).mem x)
theorem qo (x : QuotM L) : I.out (qc I x) = (Q Z).c x := I.back _
theorem qj : Function.Injective (qc I) := by
  intro a b e
  exact qi Z (by rw [← qo I,← qo I,e])

def QChart : Chart I (Q Z) (quot M) where
  c := qc I
  injective := qj I
  exact x := by
    rw [mem_quot]
    constructor
    · rintro ⟨r,rfl⟩
      exact ⟨q (I.projectReal r),I.inj ((classOut I r).trans (qo I (q (I.projectReal r))).symm)⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨r,rfl⟩ := q_onto L a
      refine ⟨I.embedReal r,I.inj ?_⟩
      rw [qo,classOut,I.project_embed]
      rfl
  val := (V.self _).congr fun _ => (qo I _).symm

theorem fullJ {S : Set (QuotM L)} (hs : Full (Q Z) S) :
    ∃ R, full M.mem R (quot M) ∧ ∀ a, M.mem a R ↔ ∃ x ∈ S, a = qc I x := by
  obtain ⟨R,g,r,u,v,w⟩ := (QChart I).range hs
  refine ⟨R,⟨?_,g,⟨?_,?_⟩,?_⟩,r⟩
  · intro a ha
    obtain ⟨x,_,rfl⟩ := (r _).mp ha
    exact (QChart I).inside x
  · intro p hp
    obtain ⟨a,b,k,l,e⟩ := u p hp
    exact ⟨a,b,k,l,(op_iff M _ _ _).mpr e⟩
  · simp only [app_iff]; exact v
  · simp only [app_iff]; exact w

theorem backJ {R : M.obj} (hR : full M.mem R (quot M)) :
    Full (Q Z) {a | M.mem (qc I a) R} := by
  obtain ⟨s,g,f,k⟩ := hR
  apply (QChart I).decode (g:=g) s
  · simp only [← app_iff]; exact f.2
  · simp only [← app_iff]; exact k

def toThree (a b c : α) (i : Fin 3) := if i = 0 then a else if i = 1 then b else c

theorem threeInj {a b c : α} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Function.Injective (toThree a b c) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [toThree,ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc]

theorem tripleOut {R t : M.obj} {S : Set (QuotM L)}
    (r : ∀ a, M.mem a R ↔ ∃ x ∈ S, a = qc I x) (ht : InternalJ.triple M.mem R t) :
    ∃ x : Fin 3 → QuotM L, Function.Injective x ∧ (∀ i, x i ∈ S) ∧
      I.out t = bag (Q Z) x := by
  obtain ⟨sub,a,b,c,ab,ac,bc,e⟩ := ht
  obtain ⟨x,hx,rfl⟩ := (r _).mp (sub _ ((e a).mpr (.inl rfl)))
  obtain ⟨y,hy,rfl⟩ := (r _).mp (sub _ ((e b).mpr (.inr (.inl rfl))))
  obtain ⟨z,hz,rfl⟩ := (r _).mp (sub _ ((e c).mpr (.inr (.inr rfl))))
  refine ⟨toThree x y z,threeInj (mt (congrArg _) ab) (mt (congrArg _) ac)
    (mt (congrArg _) bc),?_,?_⟩
  · intro i; fin_cases i
    · exact hx
    · exact hy
    · exact hz
  · ext v
    rw [bag,ZFSet.mem_range]
    constructor
    · intro hv
      obtain ⟨u,rfl,hu⟩ := I.onto hv
      rcases (e _).mp hu with rfl|rfl|rfl
      · exact ⟨0,(qo I x).symm⟩
      · exact ⟨1,(qo I y).symm⟩
      · exact ⟨2,(qo I z).symm⟩
    · rintro ⟨i,rfl⟩
      rw [← qo I,← I.elem,e]
      fin_cases i
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)

theorem tripleIn (x : Fin 3 → QuotM L) (hx : Function.Injective x) :
    ∃ t, InternalJ.triple M.mem (quot M) t ∧ I.out t = bag (Q Z) x := by
  let t := I.inn ((bagV (Q Z) 3).memM x)
  have mem (a) : M.mem a t ↔ ∃ i, a = qc I (x i) := by
    unfold t
    rw [I.elem,I.back,bag,ZFSet.mem_range]
    apply exists_congr
    intro i
    rw [← qo I,I.inj.eq_iff,eq_comm]
  have inj := (qj I).comp hx
  refine ⟨t,⟨?_,qc I (x 0),qc I (x 1),qc I (x 2),inj.ne (by decide),
    inj.ne (by decide),inj.ne (by decide),?_⟩,I.back _⟩
  · intro a ha
    obtain ⟨i,rfl⟩ := (mem a).mp ha
    exact (QChart I).inside _
  · intro a
    rw [mem]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    · rintro (e|e|e)
      · exact ⟨0,e⟩
      · exact ⟨1,e⟩
      · exact ⟨2,e⟩

def target (y : QuotM L × RealM L) := M.ordered (qc I y.1) (I.embedReal y.2).v

theorem targetOut (y : QuotM L × RealM L) :
    I.out (target I y) = ((Q Z).prod (C Z)).c y := by
  unfold target
  rw [I.ordered,qo]
  exact congrArg _ (I.back _)

theorem targetInj : Function.Injective (target I) := by
  intro x y e
  obtain ⟨a,b⟩ := IU823FO.op_inj (M:=M) e
  exact Prod.ext (qj I a) (I.binary.symm.injective (IU823FO.Real.ext b))

theorem targetIff (p) : InternalJ.product M.mem (quot M) (cantor M) p ↔
    ∃ y, p = target I y := by
  constructor
  · rintro ⟨a,b,ha,hb,hp⟩
    obtain ⟨x,rfl⟩ := ((QChart I).exact a).mp ha
    let y : IU823FO.Real M := ⟨b,(M.power_spec _ _).mp hb⟩
    refine ⟨(x,I.projectReal y),?_⟩
    rw [(op_iff M _ _ _).mp hp]
    unfold target
    dsimp only
    rw [I.embed_project]
    rfl
  · rintro ⟨y,rfl⟩
    exact ⟨_,_,(QChart I).inside y.1,(M.power_spec _ _).mpr
      (I.embedReal y.2).sub,(op_iff M _ _ _).mpr rfl⟩

theorem jEdge (j t : M.obj) (y : QuotM L × RealM L) :
    app M.mem j t (target I y) ↔ edge (I.out j) (I.out t) (((Q Z).prod (C Z)).c y) := by
  rw [app_iff,I.elem,I.ordered,targetOut]
  rfl

include I in
theorem fixedMap (ad : IU823FO.AD M) : ∃ j, Ternary Z j := by
  obtain ⟨j,hj,hit⟩ := (fixedJ M ad).2
  refine ⟨I.out j,⟨I.inside _,?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨t,ht,eq⟩ := tripleIn I x hx
    obtain ⟨p,⟨hp,e⟩,u⟩ := hj.2 _ ht
    obtain ⟨y,rfl⟩ := (targetIff I p).mp hp
    rw [← eq]
    refine ⟨y,(jEdge I _ _ _).mp e,fun z hz => targetInj I (u _
      ⟨(targetIff I _).mpr ⟨z,rfl⟩,(jEdge I _ _ _).mpr hz⟩)⟩
  · intro p hp
    obtain ⟨v,rfl,hv⟩ := I.onto hp
    obtain ⟨t,b,ht,hb,eq⟩ := hj.1 _ hv
    obtain ⟨y,rfl⟩ := (targetIff I b).mp hb
    have r (a) : M.mem a (quot M) ↔ ∃ x ∈ Set.univ, a = qc I x := by
      simp only [Set.mem_univ,true_and]
      exact (QChart I).exact a
    obtain ⟨x,hx,_,k⟩ := tripleOut I r ht
    exact ⟨x,y,hx,by rw [(op_iff M _ _ _).mp eq,I.ordered,k,targetOut]⟩
  · intro S hs y
    obtain ⟨R,hR,r⟩ := fullJ I hs
    obtain ⟨t,ht,e⟩ := hit R hR _ ((targetIff I _).mpr ⟨y,rfl⟩)
    obtain ⟨x,hx,s,k⟩ := tripleOut I r ht
    exact ⟨x,hx,s,k ▸ (jEdge I _ _ _).mp e⟩

end IU631Final
