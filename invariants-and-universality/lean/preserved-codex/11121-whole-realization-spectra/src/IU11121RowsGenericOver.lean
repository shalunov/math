import IU11121RowsPrefixExtend
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

variable {R₀ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → Prop}

variable {R₁ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → M.obj → Prop}

variable {G' : Set V.obj} {U₃ X₃ Y₃ F₃ : W.obj}

variable [Countable V.obj] {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

theorem generic_over (mk : V.mem k J)
    (g : Generic (D₀.stages k).forcing G') (hp : D₀.order.valid p)
    (pu : Forcing.Prefix V.toSets p k u) (gu : u ∈ G') :
    ∃ G, Generic D₀.order G ∧ p ∈ G ∧ PrefixFilter D₀ G k = G' := by
  classical
  have : Nonempty V.obj := ⟨p⟩
  obtain ⟨e,he⟩ := exists_surjective_nat V.obj
  let T := {q // D₀.order.valid q ∧ ∃ v ∈ G', Forcing.Prefix V.toSets q k v}
  have step (n : ℕ) (q : T) : ∃ r : T, Forcing.Refines D₀.order r.val q.val ∧
      DecidesAt D₀.order (fun x => V.mem x (e n)) r.val := by
    obtain ⟨v,mv,pv⟩ := q.property.2
    obtain ⟨r,l,t,d⟩ := decide_over mk g q.property.1 pv mv (e n)
    exact ⟨⟨r,l.1,t⟩,l,d⟩
  let seq : ℕ → T := Nat.rec ⟨p,hp,u,gu,pu⟩ (fun n q => (step n q).choose)
  have chain (m n : ℕ) (h : m ≤ n) : Forcing.Refines D₀.order (seq n).val (seq m).val := by
    induction n,h using Nat.le_induction with
    | base => exact Forcing.self (seq _).property.1
    | succ n _ ih => exact (step n (seq n)).choose_spec.1.trans ih
  let G := {q | ∃ n, Forcing.Refines D₀.order (seq n).val q}
  have hit (n : ℕ) : (seq n).val ∈ G := ⟨n,Forcing.self (seq n).property.1⟩
  have val : ∀ q ∈ G, D₀.order.valid q := by
    rintro q ⟨_,le⟩
    exact le.2.1
  have gr (A) : ∃ q ∈ G, DecidesAt D₀.order (fun x => V.mem x A) q := by
    obtain ⟨n,rfl⟩ := he A
    exact ⟨_,hit (n+1),(step n (seq n)).choose_spec.2⟩
  have gen : Generic D₀.order G := by
    refine ⟨⟨_,hit 0⟩,val,?_,?_,gr,
      fun σ φ => internal_decide val gr (internal_forces D₀.presentation σ φ),
      fun σ φ => internal_decide val gr (internal_bad D₀.presentation σ φ)⟩
    · rintro q ⟨n,le⟩ r qr
      exact ⟨n,le.trans qr⟩
    rintro q ⟨n,h⟩ r ⟨m,l⟩
    exact ⟨_,hit (max n m),(chain n _ (le_max_left n m)).trans h,
      (chain m _ (le_max_right n m)).trans l⟩
  refine ⟨G,gen,hit 0,generics_equal (D₀.read k mk).choose (prefix_generic gen mk) g ?_⟩
  rintro y ⟨q,⟨n,rq⟩,v,qv,vy⟩
  obtain ⟨w,gw,rw⟩ := (seq n).property.2
  exact g.weaker _ gw _ ((rq.2.2.2 k mk w v rw qv).1.trans vy)

end
end IU11121.Spectra.FreshRows
