import IU611InnerStacks

/-! Absoluteness of Def on each set of the smaller universe. Support
handles the unrestricted assignments quantified over by the outer Def. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} {E : Context M α}
variable {N : Sets.{u}} [zm : ZF M] [zn : ZF N] {j : Inclusion N M}
variable {a b c d i n p q r s t v w x y : N.obj}
variable {A B C F G I K P Q R S T V W X Y : M.obj}

theorem sliceEquiv (hb : Stacks N a b) (hB : Stacks M (j.up a) B) (hs : N.mem s b)
    (e : ∀ t, N.mem t b → (M.mem (j.up t) V ↔ N.mem t v)) (x : N.obj) :
    (∃ T, M.mem T B ∧ Pushes M (j.up x) (j.up s) T ∧ M.mem T V) ↔
    ∃ t, N.mem t b ∧ Pushes N x s t ∧ N.mem t v := by
  constructor
  · rintro ⟨_,h,p,g⟩
    obtain ⟨_,ht,k,rfl⟩ := pushDown hb hB hs h p
    exact ⟨_,ht,k,(e _ ht).mp g⟩
  rintro ⟨_,h,p,g⟩
  exact ⟨_,stackUp hb hB h,pushesUp p ((hb _).mp hs),(e _ h).mpr g⟩

theorem Slice.up (hb : Stacks N a b) (hB : Stacks M (j.up a) B) (hs : N.mem s b)
    (e : ∀ t, N.mem t b → (M.mem (j.up t) V ↔ N.mem t v))
    (k : Slice N a b s v w) : Slice M (j.up a) B (j.up s) V (j.up w) := by
  intro x
  constructor
  · intro hx
    obtain ⟨_,h,rfl⟩ := (j.members ..).mp hx
    obtain ⟨l,g⟩ := (k _).mp h
    exact ⟨j.mem.mpr l,(sliceEquiv hb hB hs e _).mpr g⟩
  rintro ⟨l,g⟩
  obtain ⟨_,h,rfl⟩ := (j.members ..).mp l
  exact j.mem.mpr ((k _).mpr ⟨h,(sliceEquiv hb hB hs e _).mp g⟩)

theorem Defined.up (tr : Transparent j) (h : Defined N a w) : Defined M (j.up a) (j.up w) := by
  rcases h with rfl|⟨_,_,_,_,hb,d,hs,l⟩
  · exact .inl j.empty
  obtain ⟨B,hB⟩ := powerMaps M.omega (j.up a)
  obtain ⟨_,k,e⟩ := truthAgreement tr hb hB d
  exact .inr ⟨_,_,_,_,hB,k,stackUp hb hB hs,l.up hb hB hs e⟩

theorem Defined.down (tr : Transparent j) (h : Defined M (j.up a) W) :
    ∃ w, Defined N a w ∧ j.up w = W := by
  rcases h with rfl|⟨_,_,_,_,hB,d,hS,l⟩
  · exact ⟨_,.inl rfl,j.empty⟩
  obtain ⟨b,hb⟩ := powerMaps N.omega a
  obtain ⟨_,v,_,q,e⟩ := derivesInner tr hb hB d
  obtain ⟨_,hn,su⟩ := d.support hB
  obtain ⟨s,hs,g⟩ := innerStacks hb ((hB _).mp hS) hn
  have k := l.switch hB hS (stackUp hb hB hs) hn su g
  obtain ⟨w,hw⟩ := separate a (P:=fun x => ∃ t, N.mem t b ∧ Pushes N x s t ∧ N.mem t v)
    (by repeat' stackStep)
  have r := Slice.up hb hB hs e (w:=w) hw
  exact ⟨_,.inr ⟨_,_,_,_,hb,q,hs,hw⟩,zm.ext _ _ (fun x => (r x).trans (k x).symm)⟩

theorem absoluteDef (tr : Transparent j) (k : DefStage N a b) :
    DefStage M (j.up a) (j.up b) := by
  intro w
  constructor
  · intro hw
    obtain ⟨_,h,rfl⟩ := (j.members ..).mp hw
    exact ((k _).mp h).up tr
  intro hw
  obtain ⟨_,h,rfl⟩ := hw.down tr
  exact j.mem.mpr ((k _).mpr h)

end IU611.L
