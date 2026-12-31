import Directed.Plus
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


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

variable {g : Arithmetic M} {D₀ : Design M}

def SamePrefix (n : N M) (x y : Fn M) := ∀ k, k < n → x k = y k

theorem sameD (a : Inside x₀) (b : Inside y₀) (t : Num A p) :
    D A (fun z => SamePrefix (p z) x₀ y₀) := by
  apply D.allN
  let i := Num.norm (V.last A)
  exact (i.lt t.up).imp (((FnV.fixed a).call i).eq ((FnV.fixed b).call i))

theorem shorter (h : SamePrefix n x₀ y₀) (p : i ≤ n) : SamePrefix i x₀ y₀ :=
  fun _ l => h _ (tll l p)

theorem next_same (h : SamePrefix n x₀ y₀) (e : x₀ n = y₀ n) : SamePrefix (S n) x₀ y₀ := by
  intro k l
  rcases ltS.mp l with rfl|l
  · exact e
  exact h k l

theorem stack_zero (a : Inside x₀) : stack x₀ 0 = 0 :=
  iter_zero _ (by intro Γ A i j d k; exact ((FnV.fixed a).call d).cp k)

theorem tab_same (a : Inside x₀) (b : Inside y₀) (h : SamePrefix n x₀ y₀) :
    IU823FO.tab n x₀ = IU823FO.tab n y₀ := by
  apply D.ind (r:=fun k => SamePrefix k x₀ y₀ → IU823FO.tab k x₀ = IU823FO.tab k y₀) _ _ _ n h
  · let k := Num.norm (V.root M)
    exact (sameD a b k).imp ((k.tab (FnV.fixed a)).eq (k.tab (FnV.fixed b)))
  · intro _
    rw [IU823FO.tab,IU823FO.tab,stack_zero a,stack_zero b]
  intro k ih t
  have v := ih (shorter t (.inr (next _)))
  have e := (cp_inj v).2
  rw [IU823FO.tab,IU823FO.tab,stack_s a,stack_s b,t _ (next _),e]

theorem tab_le (a : Inside x₀) (b : Inside y₀) (h : ∀ k, k < n → x₀ k ≤ y₀ k) :
    IU823FO.tab n x₀ ≤ IU823FO.tab n y₀ := by
  have d (k : N M) : hi (IU823FO.tab k x₀) = stack x₀ k := hi_cp _ _
  have e (k : N M) : hi (IU823FO.tab k y₀) = stack y₀ k := hi_cp _ _
  apply cp_mono_right
  apply D.ind (r:=fun k => (∀ i, i < k → x₀ i ≤ y₀ i) → stack x₀ k ≤ stack y₀ k) _ _ _ n h
  · let k := Num.norm (V.root M)
    apply D.imp
    · apply D.allN
      let i := Num.norm (V.last (base M))
      exact (i.lt k.up).imp (((FnV.fixed a).call i).le ((FnV.fixed b).call i))
    simp only [←d,←e]
    exact (k.tab (FnV.fixed a)).hi.le (k.tab (FnV.fixed b)).hi
  · intro _
    rw [stack_zero a,stack_zero b]; exact refl _
  intro k ih t
  rw [stack_s a,stack_s b]
  exact ll (cp_mono_left (t _ (next _)) _)
    (cp_mono_right (ih (fun _ l => t _ (trans l (next _)))) _)

theorem past_same (a : Inside r₀) (b : Inside x₀) (c : Inside u) (d : Inside v)
    (h : SamePrefix n r₀ u) (l : SamePrefix n x₀ v) : past r₀ x₀ n = past u v n :=
  tab_same (pairedInside a b) (pairedInside c d) (fun k t => by rw [h k t,l k t])

def Word (g : Arithmetic M) (n w : N M) :=
  w = IU823FO.tab n (IU823FO.look w) ∧ ∀ i, i < n → IU823FO.look w i < g.size i

theorem lookIn (w : N M) : Inside (IU823FO.look w) :=
  graph_exists ((Num.const w).look (Num.norm (V.root M)))

theorem asWord (a : Inside x₀) (l : ∀ i, i < n → x₀ i < g.size i) : Word g n (IU823FO.tab n x₀) := by
  exact ⟨tab_same a (lookIn _) (fun _ t => (look_tab a t).symm),
    fun i t => by rw [look_tab a t];exact l i t⟩

theorem wordD (g : Arithmetic M) (n : N M) : LocalPred M (Word g n) := by
  intro Γ A i w
  let k := Num.norm (V.last A)
  have h : FnV A (fun z => IU823FO.look (i z)) := w.up.look k
  exact (w.eq ((Num.const n).tab h)).and (D.allN
    ((k.lt (Num.const n)).imp ((w.up.look k).lt ((FnV.fixed g.sizePC.inside).call k))))

theorem word_bound (g : Arithmetic M) (n : N M) : Bounded (Word g n) := by
  refine ⟨S (IU823FO.tab n g.size),fun w h => ltS.mpr ?_⟩
  exact ll (.inl h.1) (tab_le (lookIn w) g.sizePC.inside (fun i l => .inr (h.2 i l)))

end Product

end Directed
