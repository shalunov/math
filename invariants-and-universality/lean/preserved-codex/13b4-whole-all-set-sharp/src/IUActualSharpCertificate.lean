import IUActualSharpSet

/-! Root and theory certificates. The auxiliary ordinal predicate must fix an
actual marked enumeration of the least transitive set containing the root.
Both diagrams are checked on one and the same class of ordinals. -/

noncomputable section
namespace IU.CardinalFoundation.Silver

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms Mark Presentation Inside CutTemplate
open scoped Ordinal Cardinal
universe u
variable {κ : Cardinal.{u}} {I : Type} {m n : ℕ}

theorem subset_def (i j : I) : DefP (fun v : Values κ I => (v i).val ⊆ (v j).val) := by
  have x := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inr 0)
  apply ((x.mem (DefF.var (.inl i))).imp (x.mem (DefF.var (.inl j)))).all.congr
  intro v
  exact ⟨fun h y hy => h ⟨_,(ZFSet.isTransitive_vonNeumann _).mem_trans hy (v i).prop⟩ hy,
    fun h _ hy => h hy⟩

theorem transitive_def (i : I) : DefP (fun v : Values κ I => (v i).val.IsTransitive) := by
  let j : I ⊕ Fin 1 := .inr 0
  have sub := subset_def (κ := κ) j (.inl i)
  apply (((DefF.var j).mem (DefF.var (.inl i))).imp sub).all.congr
  intro v
  exact ⟨fun h y hy => h ⟨_,(ZFSet.isTransitive_vonNeumann _).mem_trans hy (v i).prop⟩ hy,
    fun h _ hy => h _ hy⟩

theorem carrier_def (hk : κ.IsInaccessible) (x t : I) :
    DefP (fun v : Values κ I => (v t).val = carrier (v x).val) := by
  let j : I ⊕ Fin 1 := .inr 0
  have least' := ((transitive_def (κ := κ) j).imp (((DefF.var (.inl x)).mem (DefF.var j)).imp
    (subset_def (.inl t) j))).all
  apply ((transitive_def t).and (((DefF.var x).mem (DefF.var t)).and least')).congr
  intro v
  constructor
  · rintro ⟨ht,hx,sub⟩
    exact ZFSet.ext fun _ => ⟨fun h => sub ⟨_,(Presentation.small hk (v x).prop).1⟩
      (Presentation.transitive _) (Presentation.root_mem _) h,
      fun h => Presentation.least ht hx h⟩
  · intro e
    change (v t).val.IsTransitive ∧ (v x).val ∈ (v t).val ∧
      ∀ y : Cell κ, y.val.IsTransitive → (v x).val ∈ y.val → (v t).val ⊆ y.val
    rw [e]
    exact ⟨Presentation.transitive _,Presentation.root_mem _,fun _ => Presentation.least⟩

theorem decoded_def (d e i t g x : I) :
    DefP (fun v : Values κ I => Decoded (v d) (v e) (v i) (v t) (v g) (v x)) := by
  let f : Fin 6 → I := ![d,e,i,t,g,x]
  apply (apply_def (κ := κ) decodeFormula f).congr
  intro v
  have eq : v ∘ f = ![v d,v e,v i,v t,v g,v x] := by
    apply funext
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  rw [eq]
  exact realize_decode (ZFSet.isTransitive_vonNeumann _) _ _ _ _ _ _

/-- A check at two cuts c,b of one independently validated class. -/
def EMCheck (hk : κ.IsInaccessible) (p : Data κ) (P c b R s : Cell κ) : Prop :=
  Valid hk p P ∧ ∃ D E : Cell κ, Level (V κ) om P.val c.val D.val ∧
    Level (V κ) om P.val b.val E.val ∧ Diagram (V κ) P.val D.val R.val E.val s.val

theorem em_def (hk : κ.IsInaccessible) (ρ : Fixed → I) (P c b R s : I) :
    DefP (fun v : Values κ I => EMCheck hk (v ∘ ρ) (v P) (v c) (v b) (v R) (v s)) := by
  let j : I → (I ⊕ Fin 1) ⊕ Fin 1 := Sum.inl ∘ Sum.inl
  let d : (I ⊕ Fin 1) ⊕ Fin 1 := .inl (.inr 0)
  let e : (I ⊕ Fin 1) ⊕ Fin 1 := .inr 0
  have cut (i k) := level_def hk (omega_def hk) (DefF.var (j P)) (DefF.var (j i)) (DefF.var k)
  have diag := diagram_def hk (j P) d (j R) e (j s)
  exact (valid_def hk ρ P).and ((cut c d).and ((cut b e).and diag)).ex.ex

def EM (κ : Cardinal.{u}) (C : ZFSet.{u} → Prop) (P : ZFSet.{u}) (c b : Ordinal.{u})
    (R s : ZFSet.{u}) : Prop :=
  GoodClass κ C P ∧ s = DiagramSet P (levels P c) R (levels P b)

theorem em_iff (hk : κ.IsInaccessible) (p : Data κ) (P R s : Cell κ)
    {c b : Ordinal.{u}} (hc : c < κ.ord) (hb : b < κ.ord) :
    EMCheck hk p P ⟨_,ord_mem hc⟩ ⟨_,ord_mem hb⟩ R s ↔ EM κ (Points hk p) P.val c b R.val s.val := by
  constructor
  · rintro ⟨h,D,E,d,e,g⟩
    have eq := (diagram_iff hk P D R E s).mp g
    rw [(level_iff hk P D hc).mp d,(level_iff hk P E hb).mp e] at eq
    exact ⟨(valid_iff hk p P).mp h,eq⟩
  · rintro ⟨h,eq⟩
    let D : Cell κ := ⟨_,small hk P.val hc⟩
    let E : Cell κ := ⟨_,small hk P.val hb⟩
    exact ⟨(valid_iff hk p P).mpr h,D,E,(level_iff hk P D hc).mpr rfl,
      (level_iff hk P E hb).mpr rfl,(diagram_iff hk P D R E s).mpr eq⟩

def Marked (x P δ a e i T g : Cell κ) : Prop :=
  δ.val.IsOrdinal ∧ P.val ⊆ δ.val ∧ T.val = carrier x.val ∧ Decoded a e i T g x

def FixedAt (P δ a T g : Cell κ) (c : Ordinal.{u}) : Prop :=
  δ.val ∈ levels P.val c ∧ a.val ∈ levels P.val c ∧ T.val ∈ levels P.val c ∧
    g.val ∈ levels P.val c

def RootCheck (x P δ a e i T g c : Cell κ) : Prop :=
  Marked x P δ a e i T g ∧ ∃ D : Cell κ, Level (V κ) om P.val c.val D.val ∧
    δ.val ∈ D.val ∧ a.val ∈ D.val ∧ T.val ∈ D.val ∧ g.val ∈ D.val

theorem root_definable (hk : κ.IsInaccessible) (x P δ a e i T g c : I) :
    DefP (fun v : Values κ I =>
      RootCheck (v x) (v P) (v δ) (v a) (v e) (v i) (v T) (v g) (v c)) := by
  have mk := (DefP.ordinalVar δ).and ((subset_def P δ).and
    ((carrier_def hk x T).and (decoded_def a e i T g x)))
  have y := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inr 0)
  have f (j : I) := (DefF.var (.inl j)).mem y
  have cut := level_def hk (omega_def hk) (DefF.var (.inl P)) (DefF.var (.inl c)) y
  exact mk.and (cut.and ((f δ).and ((f a).and ((f T).and (f g))))).ex

theorem root_check_iff (hk : κ.IsInaccessible) (x P δ a e i T g : Cell κ)
    {c : Ordinal.{u}} (hc : c < κ.ord) :
    RootCheck x P δ a e i T g ⟨_,ord_mem hc⟩ ↔ Marked x P δ a e i T g ∧ FixedAt P δ a T g c := by
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨D,h,r⟩
    rw [(level_iff hk P D hc).mp h] at r
    exact r
  · intro h
    exact ⟨⟨_,small hk P.val hc⟩,(level_iff hk P _ hc).mpr rfl,h⟩

/-- The pieces of the certificate are actual sets. The data p are used only
as a finite definition of a class, never as evidence of its correctness. -/
def Certificate (hk : κ.IsInaccessible) (p : Data κ) (x s : Cell κ)
    (v : Values κ (Fin 11)) : Prop :=
  Point hk p (v 0).val ∧ Point hk p (v 1).val ∧ Reps hk p (v 0) (v 1) (v 2) ∧
  RootCheck x (v 3) (v 4) (v 7) (v 8) (v 9) (v 5) (v 6) (v 0) ∧
  EMCheck hk p (v 3) (v 0) (v 1) (v 2) (v 10) ∧ EMCheck hk p x (v 0) (v 1) (v 2) s

def IsSharp (hk : κ.IsInaccessible) (x s : Cell κ) : Prop :=
  ∃ (p : Data κ) (v : Values κ (Fin 11)), Certificate hk p x s v

theorem sharp_def (hk : κ.IsInaccessible) :
    DefP (fun v : Values κ (Fin 2) => IsSharp hk (v 0) (v 1)) := by
  let J := (Fin 2 ⊕ Fixed) ⊕ Fin 11
  let i : Fixed → J := Sum.inl ∘ Sum.inr
  let x : J := .inl (.inl 0)
  let s : J := .inl (.inl 1)
  let y : Fin 11 → J := Sum.inr
  have root := root_definable hk x (y 3) (y 4) (y 7) (y 8) (y 9) (y 5) (y 6) (y 0)
  have tests := (em_def hk i (y 3) (y 0) (y 1) (y 2) (y 10)).and
    (em_def hk i x (y 0) (y 1) (y 2) s)
  have valid := (reps_def hk i (y 0) (y 1) (y 2)).and (root.and tests)
  exact ((point_def hk i (y 0)).and ((point_def hk i (y 1)).and valid)).exs.exs

def sharpTest (hk : κ.IsInaccessible) : language.Formula (Fin 2) := (sharp_def hk).choose

/-- External meaning on arbitrary proposed sets, in terms of the actual
relative levels, unbounded class of indiscernibles and full signed diagrams. -/
def SharpMeaning (hk : κ.IsInaccessible) (x s : Cell κ) : Prop :=
  ∃ (p : Data κ) (c b : Ordinal.{u}) (R P δ a e i T g t : Cell κ),
    Representatives (Points hk p) c b R.val ∧ Marked x P δ a e i T g ∧ FixedAt P δ a T g c ∧
      EM κ (Points hk p) P.val c b R.val t.val ∧ EM κ (Points hk p) x.val c b R.val s.val

theorem sharp_iff (hk : κ.IsInaccessible) (x s : Cell κ) :
    Holds κ (sharpTest hk) ![x,s] ↔ SharpMeaning hk x s := by
  apply ((sharp_def hk).choose_spec ![x,s]).trans
  change IsSharp hk x s ↔ _
  constructor
  · rintro ⟨p,v,l,r,k,z,y,h⟩
    have hc := ZFSet.mem_vonNeumann.mp (v 0).prop
    have hb := ZFSet.mem_vonNeumann.mp (v 1).prop
    have ce : v 0 = ⟨_,ord_mem hc⟩ := Subtype.ext l.1.toZFSet_rank_eq.symm
    have be : v 1 = ⟨_,ord_mem hb⟩ := Subtype.ext r.1.toZFSet_rank_eq.symm
    have cc := l.1.toZFSet_rank_eq
    have bb := r.1.toZFSet_rank_eq
    refine ⟨p,(v 0).val.rank,(v 1).val.rank,v 2,v 3,v 4,v 7,v 8,v 9,v 5,v 6,v 10,?_,?_⟩
    · apply (reps_iff hk p _ hc hb).mp
      rw [← ce,← be,cc,bb]
      exact ⟨l,r,k⟩
    · rw [ce] at z
      rw [ce,be] at y h
      obtain ⟨u,f⟩ := (root_check_iff hk _ _ _ _ _ _ _ _ hc).mp z
      exact ⟨u,f,(em_iff hk p _ _ _ hc hb).mp y,(em_iff hk p _ _ _ hc hb).mp h⟩
  · rintro ⟨p,c,b,R,P,δ,a,e,i,T,g,t,r,u,f,l,h⟩
    have hc := class_lt h.1.1 r.1
    have hb := class_lt h.1.1 r.2.1
    obtain ⟨d,q,k⟩ := (reps_iff hk p R hc hb).mpr r
    exact ⟨p,![⟨_,ord_mem hc⟩,⟨_,ord_mem hb⟩,R,P,δ,T,g,a,e,i,t],d,q,k,
      (root_check_iff hk _ _ _ _ _ _ _ _ hc).mpr ⟨u,f⟩,(em_iff hk p P R t hc hb).mpr l,
      (em_iff hk p x R s hc hb).mpr h⟩

end IU.CardinalFoundation.Silver
