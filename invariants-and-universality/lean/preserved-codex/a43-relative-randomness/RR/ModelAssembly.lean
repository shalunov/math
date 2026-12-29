import RR.ModelCanonical
import RR.ModelFiniteExtraction

/-! Checked connection of the actual joint field to the finite consumer.
No assumption of Recovery, Extraction, or a simultaneous lift is needed. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Assembly
universe u
variable {M : Model.{u}}
open Classical Listing Listing.Lottery Consumer Chart
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

def Expensive (B R E : Real M) (q : Op M) (g : Real M → Real M) :=
  ¬ Below R B ∧
  ¬ Thin (fun x => ¬AllOpen E x ∧ Recovers g R x) (eighth M) ∧
  ∀ (p : Op M) (L : Real M), Small L → (∀ x, ¬AllOpen L x → Single p R x) →
    ∃ n, S (S (eighth M)) ≤ n ∧ PersistentStep B R q p (S (S (eighth M))) n

def Barrier (B E : Real M) (q : Op M) (g : Real M → Real M) :=
  ∀ (A : Moves M) (c : Coins A.m) (b : N M),
    ∃ (U : Real M) (p r : Op M), Bound U b ∧
      (∀ x, ¬OpenAt U b x → ¬AllOpen E x) ∧
      ∀ G, Clean A G → (∀ x, G x → ¬OpenAt U b x) →
        WorksOn A g G p r ∧
        let J := result A c r G g
        let R := parameter J
        BiD J ∧ J = update A c r J ∧
        (∀ x, G x → ∀ y, J x y = visible g x) ∧
        (∀ i, bit R i = 1 ↔ High J (lo i) (sample (hi i)) (lo (hi i))) ∧
        Thin (fun x => G x ∧ ¬ Below (visible g x) (join R (graph x))) (eighth M) ∧
        (Thin (fun x => ¬G x) (eighth M) →
          (¬Thin (fun x => G x ∧ ¬ Below R (visible g x)) (eighth M) ∨ Expensive B R E q g))

theorem barrier (ad : AD M) {B D E : Real M} {g : Real M → Real M} {q : Op M}
    (names : ∀ x, ¬AllOpen D x → Names B q x) (d : Small D)
    (v : Field (fun x => (g x).v)) (s : Small E)
    (e : ∀ x, ¬AllOpen E x → ¬AllOpen D x)
    (f : ∀ x y, ¬AllOpen E x → ¬AllOpen E y → degree x = degree y →
      degree (g x) = degree (g y))
    (z : ∀ x, ¬AllOpen E x → TLe (name B q x) (g x) ∧ ¬TLe (g x) (name B q x))
    (bad : ¬∃ x r, ¬AllOpen E x ∧ TLe r (g x) ∧ MartinLof (name B q x) r) :
    Barrier B E q g := by
  intro A c b
  obtain ⟨U,p,r,w,m,h⟩ := plan ad v s f A b
  refine ⟨U,p,r,w,m,fun G t u => ?_⟩
  let J := result A c r G g
  let R := parameter J
  have a := h G t u
  have jd : BiD J := resultD A c r t.1 v
  have j (x) (y : G x) := result_good A c r t.1 v y
  have rev := parameter_reverse ad t.1 v jd j
  refine ⟨a,jd,Lottery.fixed A c r t.1 v a.2.2,j,parameter_bit jd,rev,?_⟩
  intro large
  apply Classical.or_iff_not_imp_left.mpr
  intro ok
  have pos := positive_intersection large (fun x o => m x (u x o)) (not_not.mp ok) rev
  exact ⟨higher_record names e z ⟨_,pos⟩,pos,
    fun _ _ l y => expensive_grid names d e (fun x t => (z x t).1) pos bad l y⟩

def Failure (F : Real M → M.obj) (b : Real M) :=
  ∀ v : Real M,
    let B := law b v
    let q := reader M
    let a := name B q
    ∃ (g : Real M → Real M) (C E : Real M), Field (fun x => (g x).v) ∧
      (∀ x, Reads C x (g x)) ∧ Small E ∧
      (∀ x, ¬AllOpen E x → TLe b (a x) ∧ TLe x (a x) ∧ F (a x) = degree (g x) ∧
        TLe (a x) (g x) ∧ ¬TLe (g x) (a x) ∧ ∀ r, TLe r (g x) → ¬MartinLof (a x) r) ∧
      (∀ x y, ¬AllOpen E x → ¬AllOpen E y → degree x = degree y →
        degree (g x) = degree (g y)) ∧
      Barrier B E q g

theorem failure_of_not_cofinal (ad : AD M) {F : Real M → M.obj} (f : DegreeMap F)
    (h : OnCone (Raises F)) (p : ¬∀ b : Real M, ∃ x, TLe b x ∧ RandomBelow F x) :
    ∃ b, Failure F b := by
  obtain ⟨b₀,bad⟩ := Classical.not_forall.mp p
  obtain ⟨b₁,raises⟩ := h
  let b := join b₀ b₁
  refine ⟨b,fun v => ?_⟩
  let B := law b v
  let q := reader M
  let a := name B q
  obtain ⟨D,d,t⟩ := law_names b v
  obtain ⟨k,i⟩ := name_domain (base_below b v) t
  obtain ⟨g,C,E,l,r,s,e,w,u⟩ := select_common ad f (name_field B q) d i
  have g₀ (x) (o : ¬AllOpen E x) : TLe b (a x) := (k x (e x o)).1
  have j (x) (o : ¬AllOpen E x) : TLe (a x) (g x) ∧ ¬TLe (g x) (a x) := by
    obtain ⟨y,z,hx,hy⟩ := raises (a x) ((join_r _ _).trans (g₀ x o))
    obtain ⟨c,_⟩ := (degree_eq _ _).mp (z.symm.trans (w x o))
    exact ⟨hx.trans c,fun t => hy (c.trans t)⟩
  have nr (x) (o : ¬AllOpen E x) (y) (c : TLe y (g x)) : ¬MartinLof (a x) y :=
    fun m => bad ⟨a x,(join_l _ _).trans (g₀ x o),g x,y,w x o,c,m⟩
  exact ⟨g,C,E,l,r,s,fun x o => ⟨g₀ x o,(k x (e x o)).2,w x o,(j x o).1,(j x o).2,
    nr x o⟩,u,barrier ad t d l s e u j (fun ⟨x,y,o,c,m⟩ => nr x o y c m)⟩

/-- No extra premise. If the literal model theorem fails then a common
cone base witnesses the obstruction for every input law parameter. -/
theorem failure_of_not_AD (p : ¬ ADTheorem.{u}) :
    ∃ M : Model.{u}, AD M ∧ DC M ∧ ∃ F : Real M → M.obj, DegreeMap F ∧
      OnCone (Raises F) ∧ ∃ b, Failure F b := by
  rw [cofinal_iff] at p
  obtain ⟨M,z⟩ := Classical.not_forall.mp p
  obtain ⟨ad,z⟩ := Classical.not_imp.mp z
  obtain ⟨dc,z⟩ := Classical.not_imp.mp z
  obtain ⟨F,z⟩ := Classical.not_forall.mp z
  obtain ⟨f,z⟩ := Classical.not_imp.mp z
  obtain ⟨h,z⟩ := Classical.not_imp.mp z
  exact ⟨M,ad,dc,F,f,h,failure_of_not_cofinal ad f h z⟩

end RR.Internal.Assembly
