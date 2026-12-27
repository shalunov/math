import IU611AbsoluteDef

/-! Idempotence of the actual internal relative hierarchy. The inner
universe satisfies V = L(P(C)) for its own Cantor space. No such premise
is required of the original universe. -/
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

theorem levelAgreement (tr : Transparent j) (h : Level N a i t) :
    Level M (j.up a) (j.up i) (j.up t) := by
  have dr := tr (Level N a) (by apply D.binary;apply D.level <;> fo)
  let Bad := fun I => ∃ Y T, RelUp j (Level N a) I Y ∧ Level M (j.up a) I T ∧ Y ≠ T
  have bd : D (Context.base M) Bad := by
    unfold Bad;repeat' first | apply two dr | apply D.level | foStep
  obtain ⟨T,k⟩ := levelExists (j.up a) (j.ordinal h.1)
  suffices eq : j.up t = T from eq.symm ▸ k
  apply Classical.byContradiction
  intro ne
  obtain ⟨_,_,⟨_,w,⟨m,v,rfl,rfl,o⟩,g,no⟩,low⟩ :=
    leastOrd bd ⟨_,k.1,_,_,RelUp.spec.mpr h,k,ne⟩
  have prev {l y} (l₁ : N.mem l m) (hy : Level N a l y) : Level M (j.up a) (j.up l) (j.up y) := by
    obtain ⟨Y,u⟩ := levelExists (j.up a) (j.ordinal hy.1)
    have eq : j.up y = Y := Classical.byContradiction fun bad =>
      low _ (j.mem.mpr l₁) ⟨_,_,RelUp.spec.mpr hy,u,bad⟩
    exact eq.symm ▸ u
  apply no
  apply zm.ext
  intro x
  rw [g.mem]
  constructor
  · intro hx
    obtain ⟨x,hx',rfl⟩ := (j.members ..).mp hx
    rcases (o.mem _).mp hx' with k|⟨_,_,l,u,e⟩
    · exact .inl (j.mem.mpr k)
    exact .inr ⟨_,_,j.mem.mpr l,prev l u,e.up tr⟩
  rintro (e|⟨_,_,hl,hy,e⟩)
  · obtain ⟨_,l,rfl⟩ := (j.members ..).mp e
    exact j.mem.mpr ((o.mem _).mpr (.inl l))
  obtain ⟨_,l,rfl⟩ := (j.members ..).mp hl
  obtain ⟨_,u⟩ := levelExists a (memberOrd o.1 l)
  rw [hy.unique (prev l u)] at e
  obtain ⟨_,p,rfl⟩ := e.down tr
  exact j.mem.mpr ((o.mem _).mpr (.inr ⟨_,_,l,u,p⟩))

def Natural (N : Sets.{u}) [ZF N] (c : N.obj) :=
  ∃ t, TC N (N.power c) t ∧ ∀ x, Inner N t x

theorem idempotent (ha : M.isTrans A) [Z : ZF (model ha)] (t : (model ha).obj)
    (e : (inc ha).up t = A) : ∀ x, Inner (model ha) t x := by
  intro x
  let j := inc ha
  obtain ⟨i,y,k,l⟩ := x.property
  let m : (model ha).obj := ⟨i,innerOrdinal ha k.1⟩
  have o : (model ha).Ordinal m := (innerOrdinalIff ha m).mp k.1
  obtain ⟨v,hv⟩ := levelExists t o
  have w := levelAgreement (transparentInc ha) hv
  rw [e] at w
  have q : M.mem (j.up x) y := l
  rw [k.unique w] at q
  exact ⟨_,_,hv,j.mem.mp q⟩

theorem naturalModel {C : M.obj} (h : TC M (M.power C) A) [Z : ZF (model h.2.1)]
    {u : (model h.2.1).obj} (k : Shared (inc h.2.1) u) (e : (inc h.2.1).up u = C) :
    Natural (model h.2.1) u := by
  let j := inc h.2.1
  let t : (model h.2.1).obj := ⟨A,(levelZero A).inner⟩
  have eq : j.up ((model h.2.1).power u) = M.power C :=
    k.power.trans (congrArg M.power e)
  refine ⟨t,⟨j.mem.mp ?_,j.trans.mp h.2.1,fun b hb tr => j.sub.mp ?_⟩,idempotent _ t rfl⟩
  · rw [eq]
    exact h.1
  apply h.2.2 _ _ (j.trans.mpr tr)
  exact Eq.mp (congrArg (fun x => M.mem x (j.up b)) eq) (j.mem.mpr hb)

end IU611.L
