import CohenCut.Replacement
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenCut
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
open CohenInternal
open RR.Internal.Listing.Lottery.Shift
variable {a₀ b₀ u₀ p₀ : N M} {α β γ δ ε ζ η : Fn M}
open CohenAssembly
variable {X Y Z : Γ → Real M} {I J K₀ H L Q T : Γ → N M} {p : N M}
variable {T₀ Q₀ : Real M → Prop} {F : N M → Real M → Prop}

def forcesRow (U : Real M) (i w v : N M) :=
  ∀ x, InCyl x (IU823FO.put w v) → OpenAt U i x

theorem forceD (U : Real M) (i : Num C I) (w : Num C J) (v : Num C K₀) :
    D C (fun z => forcesRow U (I z) (J z) (K₀ z)) := by
  apply D.allR
  let x := RV.view (IU823FO.V.last C)
  exact (inCylD x (w.up.put v.up)).imp (openD (RV.const _) i.up x)

def advance (U : Real M) (i w : N M) := IU823FO.put w (minim (forcesRow U i w))

theorem advance_step (U : Real M) : Step (advance U) := by
  intro Γ C I J i w
  exact w.put (minD (P:=fun z => forcesRow U (I z) (J z))
    (forceD U i.up w.up (Num.norm (IU823FO.V.last _))))

theorem advance_into (u : Dense U) (i w : N M) :
    ∀ x, InCyl x (advance U i w) → OpenAt U i x := by
  apply (min_spec (P:=forcesRow U i w) (fun a => forceD U (Num.const _) (Num.const _) a) _).1
  obtain ⟨x,h,v,g,b⟩ := u i w
  let n := S (plus (lo w) (lo v))
  obtain ⟨c,l⟩ := through (n:=n) h (llt (leP _ _) (next _))
  refine ⟨Cyl x n, fun y j => ⟨v,g,b.transfer ?_⟩⟩
  have q := c.same j
  rw [l] at q
  exact q.mono (ll (leQ _ _) (le_of_lt (next _)))

theorem dense_point (u : Dense U) (w : N M) : ∃ x, InCyl x w ∧ AllOpen U x := by
  let f := iter w (advance U)
  have p : Inside f := graph_exists (Num.iter (s:=fun _ => advance U)
    (Num.const w) (Num.norm (IU823FO.V.root M))
    (advance_step U (Num.norm (IU823FO.V.last (base M))).up (Num.norm (IU823FO.V.last _))))
  have e (i) : f (S i) = advance U i (f i) := iter_succ _ (advance_step U) _
  have q : Chain f :=
    ⟨p,fun i => by rw [e]; exact grow _ _,fun i => by rw [e]; exact prePut _ _⟩
  have d : Inside (lim f) := by
    obtain ⟨_,t⟩ := p.repr
    unfold lim
    rw [t]
    apply graph_exists
    fpure
  have a (i) : InCyl (tape (lim f)) (f i) := fun j h =>
    (d.bit_tape j).trans (congrArg IU823FO.bool (q.readout h))
  have b := a 0
  rw [show f 0 = w from iter_zero _ (advance_step U)] at b
  refine ⟨_,b,fun i => advance_into u i (f i) _ ?_⟩
  rw [← e]
  exact a _

theorem point_at (p : residual T₀) (w : N M) : ∃ x, InCyl x w ∧ T₀ x := by
  obtain ⟨D,h,q⟩ := p
  obtain ⟨x,b,a⟩ := dense_point h w
  exact ⟨x,b,q x a⟩

/-- The restriction of an internal predicate to a coded residual domain
is locally constant. Only the first bit of the category answer is used. -/
theorem continuous_piece (ad : AD M) (d : Region M T₀) :
    ∃ U, Dense U ∧ ∀ x, AllOpen U x → ∃ k, ∀ y,
      AllOpen U y → Agree x y k → (T₀ y ↔ T₀ x) := by
  let X := M.power M.omega
  let B := fun z => ∃ a b : Real M, z = M.ordered a.v b.v ∧ (bit b 0 = 1 ↔ T₀ a)
  have l : D (base M) B := by
    apply D.exR;apply D.exR
    let a := (RV.view (IU823FO.V.last (base M))).up
    let b := RV.view (IU823FO.V.last (base M).up)
    exact ((IU823FO.V.root M).up.up.eq (a.v.ord b.v)).and
      (((bitD b (Num.const _)).eq (Num.const _)).iff (d a))
  obtain ⟨R,e⟩ := sep (M.power (M.power X)) l
  have t : Total M R := by
    intro a
    obtain ⟨b,r⟩ := sep M.omega (d (A:=base M) (RV.const a))
    let v : Real M := ⟨b,fun z hz => ((r z).mp hz).1⟩
    refine ⟨v,(e _).mpr ⟨pair_bound ((M.power_spec _ _).mpr a.sub)
      ((M.power_spec _ _).mpr v.sub),a,v,rfl,?_⟩⟩
    rw [bit_one]
    change M.mem (0:N M).v b ↔ _
    rw [r,and_iff_right (0:N M).ok]
  obtain ⟨s,h,w⟩ := cat_strategy ad t
  obtain ⟨D,u,g⟩ := (both_banks h).2
  have q (a) (v : AllOpen D a) : bit (answer s a) 0 = 1 ↔ T₀ a := by
    have r := w _ _ (left_in h a) (right_in h a) (follows_II h a)
    rw [reads_input h (g a v)] at r
    obtain ⟨b,c,j,p⟩ := ((e _).mp r).2
    obtain ⟨x,y⟩ := op_inj (M:=M) j
    unfold answer
    rw [Real.ext y,Real.ext x]
    exact p
  refine ⟨D,u,fun x v => ?_⟩
  obtain ⟨k,r⟩ := stable_bit h (g x v) 0
  refine ⟨k,fun y f a => ?_⟩
  rw [← q x v,← q y f,r y a]

end CohenCut
