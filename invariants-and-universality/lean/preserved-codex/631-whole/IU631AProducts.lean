import IU631AOmega
open IU16410 IU823FO IU633FO Classical
open InvariantsUniversality.Chapter6.InternalJ
noncomputable section
namespace IU631Arbitrary
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {n k : N M} {A B D₀ K P X Y T U R F g f t x y z : M.obj}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000


/-- H(B) in the statement, including the existential three-tag condition. -/
def H (n : N M) (B P T : M.obj) :=
  Size n B T ∧ ∃ I, M.mem I P ∧ ∃ D, triple M.mem T D ∧ M.sub D I

def Test (n : N M) (K P f : M.obj) :=
  graph M.mem f (fun a => ∃ r T, M.mem r (cantor M) ∧ H n K P T ∧ a = M.ordered r T)
    (fun γ => M.mem γ K) ∧
  ∀ B, full M.mem B K → ∀ γ, M.mem γ K →
    ∃ r T, M.mem r (cantor M) ∧ H n B P T ∧ app M.mem f (M.ordered r T) γ

theorem hWindow (hn : three M ≤ n) (caseP : P = M.pair K K ∨ n = three M)
    (s : M.sub B K) (T : M.obj) : H n B P T ↔ Window n B P T := by
  constructor
  · rintro ⟨t,I,i,D,d,c⟩
    rcases caseP with rfl|rfl
    · exact ⟨t,K,(M.pair_spec _ _ _).mpr (.inl rfl),fun _ x => s _ (t.1 _ x)⟩
    · exact ⟨t,I,i,(sizeEq (threeSize d) t d.1) ▸ c⟩
  · rintro ⟨t,I,i,b⟩
    obtain ⟨g,hg,r⟩ := fromSize t
    obtain ⟨a,l,m⟩ := first hn
    obtain ⟨u,v,w⟩ := distinct hn hg
    have k (x) (hx : M.mem x n.v) := (r _).mpr (show ∃ y, M.mem y n.v ∧
      read M g x = read M g y from ⟨_,hx,rfl⟩)
    have d := tri (k _ a) (k _ l) (k _ m) u v w
    exact ⟨t,I,i,_,d,fun _ e => b _ (d.1 _ e)⟩

theorem testRule (hn : three M ≤ n) (caseP : P = M.pair K K ∨ n = three M) (f : M.obj) :
    Test n K P f ↔ Rule n K P f := by
  have e : H n K P = Window n K P :=
    funext fun _ => propext (hWindow hn caseP (fun _ a => a) _)
  unfold Test Rule Args
  rw [e]
  constructor
  · rintro ⟨g,o⟩
    refine ⟨g,?_⟩
    intro B h γ a
    obtain ⟨r,T,b,t,v⟩ := o B h γ a
    exact ⟨r,T,b,(hWindow hn caseP h.1 T).mp t,v⟩
  · rintro ⟨g,o⟩
    refine ⟨g,?_⟩
    intro B h γ a
    obtain ⟨r,T,b,t,v⟩ := o B h γ a
    exact ⟨r,T,b,(hWindow hn caseP h.1 T).mpr t,v⟩

/-- Theorem 6.3.1 (Products). No restriction on the membership relation
beyond the ZF model interface. All set witnesses are objects of M. -/
theorem printed_products_6_3_1 (M : Model.{u}) (ad : AD M) (K P : M.obj)
    (k : (model M).ordinal K) (initial : ∀ a, M.mem a K → ¬ (model M).full K a)
    (n : N M) (hn : three M ≤ n)
    (casesK :
      (K = M.omega ∧ P = M.pair K K) ∨
      (M.mem M.omega K ∧ ¬(model M).omegaCofinal M.omega K ∧ P = M.pair K K) ∨
      (M.mem M.omega K ∧ (model M).omegaCofinal M.omega K ∧
        (model M).partition M.omega K P ∧ n = three M)) :
    ((∃ W, Witness M n (ProdQ M K) W) ↔ ∃ f, Test n K P f) ∧
    ((∃ f, Test n K P f) → Unordered n (ProdQ M K)) := by
  have p : P = M.pair K K ∨ n = three M := by
    rcases casesK with a|a|a
    · exact .inl a.2
    · exact .inl a.2.2
    · exact .inr a.2.2.2
  have e : Test n K P = Rule n K P :=
    funext fun _ => propext (testRule hn p _)
  rw [e]
  have get : (∃ f, Rule n K P f) → Unordered n (ProdQ M K) := by
    rcases casesK with ⟨rfl,rfl⟩|⟨o,cf,rfl⟩|⟨o,cf,part,rfl⟩
    · exact fun _ => (omegaAll ad hn).2.2
    · exact highPos ad k o initial cf hn
    · exact lowPos ad k o initial cf part
  refine ⟨⟨?_,fun t => ordered (get t)⟩,get⟩
  rcases casesK with ⟨rfl,rfl⟩|⟨o,_,rfl⟩|⟨o,_,part,rfl⟩
  · exact fun _ => (omegaAll ad hn).2.1
  · exact singleNec (ordinal k) ((k.1 _ o).1)
  · exact lowNec ad k o initial part

/-- The test and both witnesses always exist in the omega branch. -/
theorem products_omega (M : Model.{u}) (ad : AD M) (n : N M) (hn : three M ≤ n) :
    (∃ W, Witness M n (ProdQ M M.omega) W) ∧
    (∃ f, Test n M.omega (M.pair M.omega M.omega) f) ∧ Unordered n (ProdQ M M.omega) := by
  obtain ⟨w,⟨f,e⟩,u⟩ := omegaAll ad hn
  exact ⟨w,⟨f,(testRule hn (.inl rfl) f).mpr e⟩,u⟩

end IU631Arbitrary
