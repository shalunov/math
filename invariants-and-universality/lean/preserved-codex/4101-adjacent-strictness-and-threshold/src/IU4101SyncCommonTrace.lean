import IU4101SyncCommon
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101CodedForce.Ground
open IU4102 IU4103 IU4102.Native
universe u
variable {V : Type u} [Membership V V]
set_option maxHeartbeats 2000000

def Finds (K X Y i x y p q : V) : Prop :=
  ∃ m v, rel K y m v ∧ Common X Y i x v p q

def Blocked (P G Q J K X Y i x y p q : V) : Prop :=
  ∀ r s, Cone P G p r → Cone Q J q s → ¬ Finds K X Y i x y r s

/-- A single test decides a positive bit and a search for a matching
    child. Both are needed even at rectangles that force agreement. -/
def Probe (P G Q J K T X Y i x y p q : V) : Prop :=
  (rel T x y p ∨ No P G T x y p) ∧
  (Finds K X Y i x y p q ∨ Blocked P G Q J K X Y i x y p q)

def Unmatched (P G Q J K X Y j x y p q : V) : Prop :=
  ∃ n u, rel K x n u ∧ Blocked P G Q J K X Y j u y p q

/-- Positive comparison, or a witness against the relevant recursive
    clause. A mere negative decision would not supply those witnesses. -/
def Inspect (w L P G Q J K T U X Y i x y p q : V) : Prop :=
  Common X Y i x y p q ∨
  (void i ∧ ∃ b, b ∈ w ∧ ((rel T x b p ∧ No Q J U y b q) ∨
    (No P G T x b p ∧ rel U y b q))) ∨
  (∃ j, succ j i ∧ (Unmatched P G Q J K X Y j x y p q ∨
    Unmatched Q J P G K Y X j y x q p)) ∨
  (lim i ∧ ∃ n j u v, rel L i n j ∧ rel K x n u ∧ rel K y n v ∧
    Off P G Q J X Y j u v p q)

def Survey (w L P G Q J K T U X Y i x y p q : V) : Prop :=
  Probe P G Q J K T X Y i x y p q ∧ Probe Q J P G K U Y X i y x q p ∧
  Inspect w L P G Q J K T U X Y i x y p q

variable {w a L K B i P G T X Q J U Y p q r s x y j : V}

theorem Probe.down (l : Side w a L K w B P G T X) (m : Side w a L K w B Q J U Y)
    (hp : p ∈ P) (hq : q ∈ Q) (pr : Cone P G p r) (qs : Cone Q J q s)
    (h : Probe P G Q J K T X Y i x y p q) : Probe P G Q J K T X Y i x y r s := by
  constructor
  · exact h.1.imp (l.hits x y p r hp pr) (fun n => n.down l.frame pr)
  · rcases h.2 with ⟨k,v,kv,c⟩|b
    · exact .inl ⟨k,v,kv,c.down l m pr qs⟩
    · exact .inr fun t z rt sz => b t z (pr.trans rt l.frame hp) (qs.trans sz m.frame hq)

theorem probe_dense (l : Side w a L K w B P G T X) (m : Side w a L K w B Q J U Y)
    (hp : p ∈ P) (hq : q ∈ Q) (i x y : V) :
    ∃ r s, Cone P G p r ∧ Cone Q J q s ∧ Probe P G Q J K T X Y i x y r s := by
  classical
  have decide : ∃ t, Cone P G p t ∧ (rel T x y t ∨ No P G T x y t) := by
    by_cases h : ∃ t, Cone P G p t ∧ rel T x y t
    · obtain ⟨t,pt,v⟩ := h
      exact ⟨t,pt,.inl v⟩
    · exact ⟨p,Cone.top l.frame hp,.inr ⟨hp,fun t pt v => h ⟨t,pt,v⟩⟩⟩
  obtain ⟨t,pt,d⟩ := decide
  by_cases h : ∃ r s, Cone P G t r ∧ Cone Q J q s ∧ Finds K X Y i x y r s
  · obtain ⟨r,s,tr,qs,f⟩ := h
    exact ⟨r,s,pt.trans tr l.frame hp,qs,
      d.imp (l.hits x y t r pt.1 tr) (fun n => n.down l.frame tr),.inl f⟩
  · exact ⟨t,q,pt,Cone.top m.frame hq,d,.inr fun r s tr qs f => h ⟨r,s,tr,qs,f⟩⟩

theorem not_reach (h : ¬ Reach P G Q J K X Y j x y p q) :
    ∃ r s, Cone P G p r ∧ Cone Q J q s ∧ Unmatched P G Q J K X Y j x y r s := by
  apply Classical.byContradiction
  intro fail
  apply h
  intro n u r s nu pr qs
  apply Classical.byContradiction
  intro bad
  refine fail ⟨r,s,pr,qs,n,u,nu,?_⟩
  rintro t z rt sz ⟨k,v,kv,c⟩
  exact bad ⟨k,v,t,z,kv,rt,sz,c⟩

theorem inspect_dense (H : ZF V) (tr : Tree w a L K w B) (ia : i ∈ a)
    (l : Side w a L K w B P G T X) (m : Side w a L K w B Q J U Y)
    (xa : x ∈ w) (ya : y ∈ w) (hp : p ∈ P) (hq : q ∈ Q) :
    ∃ r s, Cone P G p r ∧ Cone Q J q s ∧ Inspect w L P G Q J K T U X Y i x y r s := by
  classical
  by_cases c : Common X Y i x y p q
  · exact ⟨p,q,Cone.top l.frame hp,Cone.top m.frame hq,.inl c⟩
  apply Classical.byContradiction
  intro failure
  apply c
  by_cases z : void i
  · apply (common_zero H tr ia l m xa ya hp hq z).mpr
    intro b r s bw pr qs
    exact ⟨fun v d => failure ⟨r,s,pr,qs,.inr (.inl ⟨z,b,bw,.inl ⟨v,d⟩⟩)⟩,
      fun d v => failure ⟨r,s,pr,qs,.inr (.inl ⟨z,b,bw,.inr ⟨d,v⟩⟩)⟩⟩
  by_cases sc : ∃ j, succ j i
  · obtain ⟨j,ji⟩ := sc
    apply (common_succ H tr ia l m xa ya hp hq ji).mpr
    constructor
    · apply Classical.byContradiction
      intro h
      obtain ⟨r,s,pr,qs,d⟩ := not_reach h
      exact failure ⟨r,s,pr,qs,.inr (.inr (.inl ⟨j,ji,.inl d⟩))⟩
    · apply Classical.byContradiction
      intro h
      obtain ⟨s,r,qs,pr,d⟩ := not_reach h
      exact failure ⟨r,s,pr,qs,.inr (.inr (.inl ⟨j,ji,.inr d⟩))⟩
  have il : lim i := ⟨z,sc⟩
  apply (common_limit H tr ia l m xa ya hp hq il).mpr
  rintro n j u v nj ⟨k,xk,nu⟩ ⟨h,yh,nv⟩
  apply Classical.byContradiction
  intro f
  obtain ⟨r,s,pr,qs,d⟩ := regular H tr l m j (tr.height.1 i ia j (ladderRankBelow tr.ladder nj))
    u v p q ((tr.branch.2 x k xk).2 n u nu) ((tr.branch.2 y h yh).2 n v nv) hp hq f
  exact failure ⟨r,s,pr,qs,.inr (.inr (.inr ⟨il,n,j,u,v,nj,⟨k,xk,nu⟩,⟨h,yh,nv⟩,d⟩))⟩

theorem survey_dense (H : ZF V) (tr : Tree w a L K w B) (ia : i ∈ a)
    (l : Side w a L K w B P G T X) (m : Side w a L K w B Q J U Y)
    (xa : x ∈ w) (ya : y ∈ w) (hp : p ∈ P) (hq : q ∈ Q) :
    ∃ r s, Cone P G p r ∧ Cone Q J q s ∧ Survey w L P G Q J K T U X Y i x y r s := by
  obtain ⟨r,s,pr,qs,d⟩ := probe_dense l m hp hq i x y
  obtain ⟨u,t,su,rt,f⟩ := probe_dense m l qs.1 pr.1 i y x
  obtain ⟨b,c,tb,uc,h⟩ := inspect_dense H tr ia l m xa ya rt.1 su.1
  have rb := rt.trans tb l.frame pr.1
  have sc := su.trans uc m.frame qs.1
  exact ⟨b,c,pr.trans rb l.frame hp,qs.trans sc m.frame hq,
    d.down l m pr.1 qs.1 rb sc,f.down m l su.1 rt.1 uc tb,h⟩

end IU4101CodedForce.Ground
