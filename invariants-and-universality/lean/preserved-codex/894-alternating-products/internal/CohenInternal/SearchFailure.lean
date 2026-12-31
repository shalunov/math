import CohenInternal.Forward
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

def EndsCL (W : Real M) (n : N M) (U : Real M) :=
  (∀ i, i < n → bit U i = bit W i) ∧ bit U n ≠ 1 ∧ bit U (S n) = 1

theorem endsCL_exists (W : Real M) (n : N M) : ∃ U, EndsCL W n U := by
  let f := fun i => if i < n then bit W i else if i = n then 0 else 1
  let i := Num.norm (V.root M)
  have b : Inside f := graph_exists (Num.cond (i.lt (Num.const _)) (bitD (RV.const W) i)
    (Num.cond (i.eq (Num.const n)) (Num.const _) (Num.const _)))
  refine ⟨tape f,fun j l => ?_,?_,?_⟩
  · rw [b.bit_tape]; unfold f; rw [ite_eq_left l,bit_bool]
  · rw [b.bit_tape]; unfold f; rw [ite_eq_right (ir n),ite_eq_left rfl,b0]
    exact Ne.symm nz
  rw [b.bit_tape]; unfold f; rw [ite_eq_right (fun t => ir _ (IU823FO.trans (next n) t)),
    ite_eq_right (Ne.symm (ne_of_lt (next n))),b1]

def SearchSpec (A U : Real M) (m : N M) (r d : Op M) :=
  ∀ j u,
    (∀ z, Commits A d j u z → Accepted U m r (cp (cp j (lo z)) u) A) ∧
    ((∃ t, Accepted U m r (cp (cp j t) u) A) ↔ ∃ z, Commits A d j u z)

def Escapes (A : Real M) (r d : Op M) (j : N M) (B : Real M) :=
  ∀ u z, Commits A d j u z → ¬Hits r (graph B) (cp (cp j (lo z)) u)

/-- A single paid search, with the whole family of cylinders and test levels
already specified before selecting a large avoided level. -/
theorem committed_search (A U : Real M) (m : N M) (r p : Op M) (b : WithinBudget A p) :
    ∃ d s, SearchSpec A U m r d ∧ Selected A d p s ∧ Paid A s := by
  obtain ⟨d,h⟩ := first_table U m r
  obtain ⟨s,v⟩ := select_program A d p
  exact ⟨d,s,h A,v,v.budget b⟩

theorem cat_search (ad : AD M) (f : ¬CatFull A W n) :
    ∃ U, EndsCL W n U ∧ ∃ e, ∀ p : Op M, WithinBudget A p →
      ∃ r d, CatForward A n e p r ∧ SearchSpec A U (S n) r d ∧
        ∃ j, ¬OverCat W n (fun T g => ¬(CatFailure e A (bank A T n n) g ∧
          Escapes A r d j (join (bank A T n n) g))) := by
  obtain ⟨U,l⟩ := endsCL_exists W n
  obtain ⟨e,u⟩ := cat_avoidance ad f
  refine ⟨U,l,e,fun p b => ?_⟩
  obtain ⟨r,h⟩ := cat_forward A n e p
  obtain ⟨d,s,x,y,t⟩ := committed_search A U (S n) r p b
  obtain ⟨j,v⟩ := u s t
  refine ⟨r,d,h,x,j,fun w => v (w.mono ?_)⟩
  rintro T G a ⟨b,g⟩
  apply a
  refine ⟨b,fun u z k o => ?_⟩
  obtain ⟨X,Y,c,i,_,_⟩ := b
  exact g ((seen_iff _ _ _ c i).mpr (y.hits k ((h T G X Y c i _).mp o)))

theorem mix_search (ad : AD M) (f : ¬MixFull A W n) :
    ∃ U, EndsCL W n U ∧ ∃ e, ∀ p : Op M, WithinBudget A p →
      ∃ r d, MixForward A n e p r ∧ SearchSpec A U (S (S n)) r d ∧
        ∃ j, ¬OverMix W n (fun T g v => ¬(MixFailure e A (bank A T n n) g v ∧
          Escapes A r d j (join (join (bank A T n n) g) v))) := by
  obtain ⟨U,l⟩ := endsCL_exists W n
  obtain ⟨e,u⟩ := mix_avoidance ad f
  refine ⟨U,l,e,fun p b => ?_⟩
  obtain ⟨r,h⟩ := mix_forward A n e p
  obtain ⟨d,s,x,y,t⟩ := committed_search A U (S (S n)) r p b
  obtain ⟨j,v⟩ := u s t
  refine ⟨r,d,h,x,j,fun w => v (w.mono ?_)⟩
  rintro T G R a ⟨b,g⟩
  apply a
  refine ⟨b,fun u z k o => ?_⟩
  obtain ⟨Z,X,Y,_,_,c,i,_,_,_⟩ := b
  exact g ((seen_iff _ _ _ c i).mpr (y.hits k ((h T G R X Y c i _).mp o)))

end CohenWords.Internal
