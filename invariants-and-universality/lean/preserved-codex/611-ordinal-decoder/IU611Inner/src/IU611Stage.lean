import IU611Satisfaction

/-! Transitive stages and the bounded formula defining the ordinals. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}
variable [z : ZF M] {a b c d e f g i j x y t : M.obj}
variable {E : Context M α} {p q v w h k s : M.obj}

section
variable {A : M.obj → Prop} {s : Nat → M.obj} {φ ψ : Formula} {m n : Nat}
omit z

@[simp] theorem conjH : Holds M A s (F.conj φ ψ) ↔ Holds M A s φ ∧ Holds M A s ψ := by
  simp [F.conj,F.neg,Holds]

@[simp] theorem disjH : Holds M A s (F.disj φ ψ) ↔ Holds M A s φ ∨ Holds M A s ψ := by
  simp only [F.disj,F.neg,Holds]
  exact ⟨fun h => (Classical.em _).imp_right h,fun h k => h.resolve_left k⟩

@[simp] theorem exH : Holds M A s (F.ex φ) ↔ ∃ x, A x ∧ Holds M A (push x s) φ := by
  simp [F.ex,F.neg,Holds]

theorem subH (ha : M.isTrans a) (hm : M.mem (s m) a) :
    Holds M (fun x => M.mem x a) s (F.sub m n) ↔ M.sub (s m) (s n) :=
  ⟨fun h i hi => h i (ha _ hm _ hi) hi,fun h i _ => h i⟩

theorem transH (ha : M.isTrans a) (hm : M.mem (s m) a) :
    Holds M (fun x => M.mem x a) s (F.trans m) ↔ M.isTrans (s m) := by
  constructor
  · intro h i hi
    have k := ha _ hm _ hi
    exact (subH (m:=0) (n:=m+1) (s:=push i s) ha k).mp (h _ k hi)
  intro h i k hi
  exact (subH (m:=0) (n:=m+1) (s:=push i s) ha k).mpr (h i hi)

theorem ordH (ha : M.isTrans a) (hm : M.mem (s m) a) :
    Holds M (fun x => M.mem x a) s (F.ord m) ↔ M.Ordinal (s m) := by
  rw [F.ord,conjH,conjH,transH ha hm]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor
    · intro h i hi
      have k := ha _ hm _ hi
      exact (transH (m:=0) (s:=push i s) ha k).mp (h _ k hi)
    intro h i k hi
    exact (transH (m:=0) (s:=push i s) ha k).mpr (h i hi)
  simp only [Holds,disjH,push]
  exact ⟨fun h i j hi hj => h i (ha _ hm _ hi) j (ha _ hm _ hj) hi hj,
    fun h i _ j _ => h i j⟩
end

theorem definedSub (h : Defined M a w) : M.sub w a := by
  rcases h with rfl|⟨_,_,_,_,_,_,_,he⟩
  · exact fun _ hx => (z.empty_spec _ hx).elim
  exact fun _ hx => ((he _).mp hx).1

theorem selfDefined (a : M.obj) : Defined M a a := by
  by_cases e : a = M.empty
  · exact .inl e
  obtain ⟨x,hx,_⟩ := z.foundation _ e
  exact definedBy (s:=env x) (.eq 0 0) (fun _ => hx) (fun _ => ⟨fun h => ⟨h,rfl⟩, And.left⟩)

theorem oldDefined (ha : M.isTrans a) (hw : M.mem w a) : Defined M a w :=
  definedBy (s:=env w) (.mem 0 1) (fun _ => hw)
    (fun _ => ⟨fun h => ⟨ha _ hw _ h,h⟩, And.right⟩)

theorem ordDefined (ha : M.isTrans a) (hi : M.Ordinal i)
    (sub : M.sub i a) (ne : ¬ M.mem i a) : Defined M a i := by
  by_cases e : i = M.empty
  · exact .inl e
  obtain ⟨y,hy,_⟩ := z.foundation _ e
  refine definedBy (s:=env y) (F.ord 0) (fun _ => sub _ hy) (fun x => ?_)
  constructor
  · intro hx
    exact ⟨sub _ hx,(ordH ha (m:=0) (s:=push x (env y)) (sub _ hx)).mpr (memberOrd hi hx)⟩
  rintro ⟨hx,h⟩
  have ho : M.Ordinal x := (ordH ha (m:=0) (s:=push x (env y)) hx).mp h
  rcases ordinalCompare ho hi with rfl|k|k
  · exact (ne hx).elim
  · exact k
  exact (ne (ha _ hx _ k)).elim

theorem defUnique (h : DefStage M a x) (k : DefStage M a y) : x = y :=
  z.ext _ _ (fun i => (h i).trans (k i).symm)

theorem powerTrans (ha : M.isTrans a) : M.isTrans (M.power a) :=
  fun _ hi _ hj => (z.power_spec ..).mpr (ha _ ((z.power_spec ..).mp hi _ hj))

theorem tcInside (ha : M.isTrans a) (hx : M.mem x a) : ∃ t, TC M x t := by
  obtain ⟨t,ht⟩ := separate a (P:=fun y => ∀ b, M.mem x b → M.isTrans b → M.mem y b) (by fo)
  refine ⟨t,(ht _).mpr ⟨hx,fun _ h _ => h⟩,?_,fun b h k y hy => ((ht _).mp hy).2 b h k⟩
  intro i hi j hj
  obtain ⟨h,k⟩ := (ht _).mp hi
  exact (ht _).mpr ⟨ha _ h _ hj,fun b h' k' => k' _ (k b h' k') _ hj⟩

theorem cantorTC (hc : Cantor M c) : ∃ t, TC M (M.power c) t := by
  have h₂ : M.sub M.two M.omega := omegaTrans M _ (z.infinity.1.2 _ (z.infinity.1.2 _ z.infinity.1.1))
  have hω := omegaTrans M
  have cc : M.sub c (M.power (M.power (M.power M.omega))) := by
    intro x hx
    have h := (hc x).mp hx
    apply (z.power_spec ..).mpr
    intro t ht
    obtain ⟨i,hi,rfl⟩ := h.1 t ht
    have hj := h₂ _ (h.2 i hi).1
    apply (z.power_spec ..).mpr
    intro u hu
    apply (z.power_spec ..).mpr
    intro j k
    rcases (z.pair_spec ..).mp hu with rfl|rfl
    · rw [single.mp k];exact hi
    rcases (z.pair_spec ..).mp k with rfl|rfl
    · exact hi
    exact hj
  apply tcInside (powerTrans (powerTrans (powerTrans (powerTrans (powerTrans hω)))))
  exact (z.power_spec ..).mpr (fun _ hx => (z.power_spec ..).mpr
    (fun _ hy => cc _ ((z.power_spec ..).mp hx _ hy)))

end IU611.L
