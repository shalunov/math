import Directed.Attach
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Design
variable {d : Design M} {I D₀ G₀ E₀ : M.obj} {F : Obs M} {O : Real M}

def twoStep (d : Design M) (J : Real M → M.obj) (P C X Y : Real M) : Option (Report M) :=
  (decoder X Y).bind (fun uv => d.decode J P C uv.1 uv.2)

def Recovered (d : Design M) (J : Real M → M.obj) (P C R Z : Real M) (I E₀ : M.obj) (i : N M) :=
  ∀ k l s t, d.twoStep J P C
    (memberAt (entry M E₀ (ev (d.slot I R Z i 0 k))) s)
    (memberAt (entry M E₀ (S (ev (d.slot I R Z i 1 l)))) t) =
      some (d.outputs (entry M I i) R (d.slot I R Z i 0 k) (d.slot I R Z i 1 l) Z)

theorem recover (h : High J P C) (g : DegreeMap J)
    (p : d.Placed I R Z i G₀) (a : Attached Q O I D₀ i G₀ E₀)
    (r : ∀ k l, d.Reads J P C I R Z i k l) : d.Recovered J P C R Z I E₀ i := by
  intro k l s t
  obtain ⟨U,V,e,u,v⟩ := a.2.1 _ _ s t (opposite (d.slot I R Z i 0 k) (d.slot I R Z i 1 l))
  rw [(p.original k l).1] at u
  rw [(p.original k l).2] at v
  unfold twoStep
  rw [e]
  exact (decode_invariant h g u v).trans (r k l)

def ProperRow (Q Y W : Real M) :=
  (∀ s, KCut Q Y (memberAt W s)) ∧
  (∀ s t, decoder (memberAt W s) (memberAt W t) = none) ∧
  ∃ m, KCut Q Y m ∧ (∀ s, degree m ≠ degree (memberAt W s)) ∧
    ∀ s t, s ≠ t → degree (memberAt W s) ≠ degree (memberAt W t) ∧
      degree (join (memberAt W s) (memberAt W t)) = degree Y ∧ glb (memberAt W s) (memberAt W t) m

theorem Attached.proper (a : Attached Q O I D₀ i G₀ E₀) (k) :
    ProperRow Q (entry M G₀ k) (entry M E₀ k) := by
  obtain ⟨m,w,z,q⟩ := (a.1 k).common
  exact ⟨fun s => ((a.1 k).atIndex s).1,a.2.2.2 k,m,w.1,z,q⟩

theorem Attached.pair (a : Attached Q O I D₀ i G₀ E₀) (s t) (e : k ≠ l) :
    let X := memberAt (entry M E₀ k) s
    let Y := memberAt (entry M E₀ l) t
    degree (join X Y) = degree O ∧
    ∃ U V, decoder X Y = some (U,V) ∧ degree U = degree (entry M G₀ k) ∧ degree V = degree (entry M G₀ l) :=
  ⟨a.2.2.1 k l s t e,a.2.1 k l s t e⟩

def Listed (d : Design M) (J : Real M → M.obj) (P C Q O R Z : Real M)
    (I D₀ : M.obj) (n : N M) :=
  ∀ i, i < n → ∃ G₀ E₀, d.Placed I R Z i G₀ ∧ Attached Q O I D₀ i G₀ E₀ ∧
    (∀ t, ProperRow Q (d.retained I R Z i t) (entry M E₀ (d.retainedPos I R Z i t))) ∧
    (∀ k l s t, degree (d.retained I R Z i k) ≠ degree (d.retained I R Z i l) →
      let X := memberAt (entry M E₀ (d.retainedPos I R Z i k)) s
      let Y := memberAt (entry M E₀ (d.retainedPos I R Z i l)) t
      degree (join X Y) = degree O ∧
      ∃ U V, decoder X Y = some (U,V) ∧ degree U = degree (d.retained I R Z i k) ∧
        degree V = degree (d.retained I R Z i l)) ∧
    (¬ d.Trouble P I R Z n → d.Recovered J P C R Z I E₀ i)

theorem listed (ad : AD M) (g : DegreeMap J) (h : High J P C) (p : TLe C B)
    (q : ∀ i, i < n → inFiber J B (join P R) T (entry M I i))
    (v : Plans J Q I D₀ n)
    (w : ∀ i, i < n → d.Good J F R (d.batch I R Z i))
    (u : ∀ i, i < n → d.Prepared Q I D₀ R Z i)
    (r : ¬ d.Trouble P I R Z n → ∀ i, i < n → ∀ k l, d.Reads J P C I R Z i k l) :
    d.Listed J P C Q (join T (Program.readout Z d.bits)) R Z I D₀ n := by
  intro i e
  obtain ⟨G₀,E₀,b,a⟩ := attach ad h p (q i e) v e (w i e) (u i e)
  refine ⟨G₀,E₀,b,a,?_,?_,fun t => recover h g b a (r t i e)⟩
  · intro k
    have x := a.proper (d.retainedPos I R Z i k)
    rwa [b.retained] at x
  intro k l s t h₀
  have z : d.retainedPos I R Z i k ≠ d.retainedPos I R Z i l := by
    intro eq
    apply h₀
    rw [← b.retained,← b.retained,eq]
  have y := a.pair s t z
  dsimp only at y
  rwa [b.retained,b.retained] at y
end Design

end Directed
