import IU11122BudgetExclusion

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

variable {L : V.obj}

theorem safe_unique (fin : ∀ w, V.mem w L ↔ FiniteSubset V.toSets w V.omega)
    (safe : SafeParameter V L q J h f y)
    (mi : V.mem i V.omega) (fi : Fired V f i y) (ei : QueryAt V q i n k a)
    (mj : V.mem j V.omega) (fj : Fired V f j y) (ej : QueryAt V q j n k b) : a=b := by
  have em := (fin _).mpr (finite_zero V V.omega)
  obtain ⟨u,mu,_,iu,fu⟩ := finite_extend fin em
    (fun _ h => (V.laws.empty_spec _ h).elim) mi fi
  obtain ⟨w,mw,uw,jw,fw⟩ := finite_extend fin mu fu mj fj
  exact Classical.byContradiction fun ne =>
    safe _ mw fw (.inl ⟨i,j,n,k,a,b,uw _ iu,jw,ei,ej,ne⟩)

def TagPresent (V : ZFCModel.{0}) (q f n y j a : V.obj) :=
  ∃ i, V.mem i V.omega ∧ Fired V f i y ∧ QueryAt V q i n j a

theorem dTagPresent (V : ZFCModel.{0}) (q f n y j a : Nat) :
    V.D (fun z => TagPresent V (z q) (z f) (z n) (z y) (z j) (z a)) := by
  unfold TagPresent Fired
  repeat' first | apply dQuerySlot | apply D.some | apply D.both | apply D.atom | apply D.atPair | apply liftatom | apply tIndex | apply tOmega

theorem safe_recipe (cat : OpenCatalog V J) (rq : RecipeQueries V J I T q)
    (fin : ∀ w, V.mem w L ↔ FiniteSubset V.toSets w V.omega)
    (safe : SafeParameter V L q J h f y) (n : V.obj) :
    ∃ p, V.Map p V.omega J ∧ ∀ j, V.mem j V.omega →
      (∀ a, TagPresent V q f n y j a → V.app p j = a) ∧
      (V.app p j ≠ openPad V → TagPresent V q f n y j (V.app p j)) := by
  obtain ⟨r,rel⟩ := V.relate V.omega J (push q (push f (push n (push y (V.env (openPad V))))))
    (fun z => TagPresent V (z 2) (z 3) (z 4) (z 5) (z 0) (z 1) ∨
      (z 1 = z 6 ∧ ¬∃ a, TagPresent V (z 2) (z 3) (z 4) (z 5) (z 0) a))
    (by repeat' first | apply dTagPresent | apply D.either | apply D.both | apply D.neg | apply D.some | apply D.equal)
  change V.Rel V.omega J r (fun j a => TagPresent V q f n y j a ∨
    (a=openPad V ∧ ¬∃ v, TagPresent V q f n y j v)) at rel
  obtain ⟨p,mp,sel⟩ := select rel (by
    intro j _
    by_cases yes : ∃ a, TagPresent V q f n y j a
    · obtain ⟨a,i,mi,fi,ei⟩ := yes
      obtain ⟨n',j',a',_,_,ma,e⟩ := rq.entry mi
      obtain ⟨rfl,rfl,rfl⟩ := rq.unique ei e
      exact ⟨_,ma,.inl ⟨i,mi,fi,ei⟩⟩
    exact ⟨_,pad_mem cat,.inr ⟨rfl,yes⟩⟩)
  refine ⟨p,mp,fun j mj => ?_⟩
  rcases sel _ mj with ⟨i,mi,fi,ei⟩|⟨eq,no⟩
  · exact ⟨fun _ h => by obtain ⟨k,mk,fk,ek⟩ := h; exact safe_unique fin safe mi fi ei mk fk ek,
      fun _ => ⟨_,mi,fi,ei⟩⟩
  exact ⟨fun a ha => (no ⟨a,ha⟩).elim,fun ne => (ne eq).elim⟩

end
end IU11122
