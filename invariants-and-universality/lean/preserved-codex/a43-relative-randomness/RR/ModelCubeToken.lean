import RR.ModelCubeMargin
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

def block (f g : Fn M) (n z l : N M) :=
  l ≤ n ∧ Stage f n z ∧ ∀ i p, i < l → p < l → Enclosed g i p (value f n z i) (depth n)

def needDepth (i p : N M) := S (plus (lo i) (plus p (probeDepth p (Chart.exponent i))))

def Token (x n i l p : N M) :=
  needDepth i p ≤ l ∧ ∃ a b, warrant i p a b ∧ Near a b p (look x (lo i)) n

theorem needDepthD (a : Num A i) (b : Num A j) :
    Num A (fun z => needDepth (i z) (j z)) :=
  (a.lo.add (b.add ((Num.const _).add (b.add a.hi.hi.hi.lo)))).s

theorem warrantD {u : Γ → N M} (a : Num A i) (b : Num A j) (c : Num A k) (d : Num A u) :
    D A (fun z => warrant (i z) (j z) (k z) (u z)) := by
  have l := a.hi.hi.hi.hi.eq (Num.const 0)
  have t := a.hi.hi.hi.lo
  exact ((Num.cond l (Num.const _) (stretchD d t)).add (stretchD a.hi.hi.lo b)).lt
    ((Num.cond l (stretchD c t) (Num.const _)).add (stretchD a.hi.lo b))

theorem nearD {u v : Γ → N M} (a : Num A i) (b : Num A j) (c : Num A k)
    (d : Num A u) (e : Num A v) :
    D A (fun z => Near (i z) (j z) (k z) (u z) (v z)) :=
  ((stretchD a e).le ((stretchD d c).add (stretchD (Num.const _) c))).and
    ((stretchD d c).le ((stretchD b e).add (stretchD (Num.const _) c)))

theorem tokenD {u v : Γ → N M} (a : Num A i) (b : Num A j) (c : Num A k)
    (d : Num A u) (e : Num A v) :
    D A (fun z => Token (i z) (j z) (k z) (u z) (v z)) := by
  apply D.and ((needDepthD c e).le d)
  apply D.exN
  apply D.exN
  have r := (Num.norm (V.last A)).up
  have s := Num.norm (V.last A.up)
  exact (warrantD c.up.up e.up.up r s).and (nearD r s e.up.up (a.look c.lo).up.up b.up.up)

theorem token_sound (v : Brackets g) (h : block f g n z l) (b : t < places n)
    (e : Token (look z t) n a r p) (s : r ≤ l) : bit (record g) a = 1 := by
  obtain ⟨j,u,w,y,d⟩ := e
  have a₀ : lo a < l := tll (ltS.mpr (leP _ _)) (ll j s)
  have i : probeDepth p (Chart.exponent a) < l :=
    tll (ltS.mpr (ll (leQ _ _) (leQ _ _))) (ll j s)
  exact certified v y d rfl (ll (.inr i) h.1)
    (sample_near h.2.1 (tll a₀ h.1) b (h.2.2 _ _ a₀ i))

theorem token_complete (h : block f g n z l) (b : t < places n)
    (e : debt g a p < credit g a p) (u : needDepth a p ≤ r) (s : r ≤ l) :
    Token (look z t) n a r p := by
  have a₀ : lo a < l := tll (ltS.mpr (leP _ _)) (ll u s)
  have i : p < l := tll (ltS.mpr (ll (leP _ _) (leQ _ _))) (ll u s)
  exact ⟨u,lo (g (cp (lo a) p)),hi (g (cp (lo a) p)),e,
    sample_near h.2.1 (tll a₀ h.1) b (h.2.2 _ _ a₀ i)⟩

end RR.Internal.Cubical
