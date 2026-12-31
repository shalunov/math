import MartinLR.Recovery.Pairs
open IU16410 IU823FO IU821FO IU8111 IU8114
open Classical RR.Internal RR.Internal.Rounding FirstJump.Coding.Internal
noncomputable section
namespace MartinLR.Recovery.Signed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {s f : Fn M} {x y r t R : Real M} {n m d i j l k : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}
variable {a b c e p q u z w B : N M} {g h : Fn M}
variable {P Q : N M → Prop} {G : Γ → Fn M}
variable {H : N M → Real M → N M → Fn M}
variable {Z : N M → Real M} {Z' : Γ → N M → Real M}

/-- The old choice used a fixed cutoff d + spanBits. The signed sum
needs a larger independently specified simultaneous cutoff. -/
def Ready (H : N M → Real M → N M → Fn M) (d w k m l : N M) :=
  OneOne (look l) m ∧ ∀ i, i < pow (spanBits d w) → ∀ n, n < k →
    GoodNode H (parentAt d w i) d (bitAt d w i) n m l

theorem readyD {L W : Γ → N M} (a : GridDef H) (d : Num A I) (w : Num A W)
    (k : Num A K) (m : Num A J) (l : Num A L) :
    D A (fun z => Ready H (I z) (W z) (K z) (J z) (L z)) := by
  apply D.and (oneD l m)
  apply D.allN
  let i := Num.norm (V.last A)
  apply D.imp (i.lt (powerD (spanD d w)).up)
  apply D.allN
  let n := Num.norm (V.last A.up)
  exact (n.lt k.up.up).imp (nodeD a (parentD d.up w.up i).up d.up.up
    (bitAtD d.up w.up i).up n m.up.up l.up.up)

theorem cut_fit (a : Majorant H) (d w k m l : N M) :
    Later fun b => ∀ i, i < pow (spanBits d w) → ∀ n, n < k →
      Fits H (parentAt d w i) d (bitAt d w i) n m l b := by
  let T := fun i n b => Fits H (parentAt d w i) d (bitAt d w i) n m l b
  have e {Γ : Type u} {A : Ctx M Γ} {I J K : Γ → N M}
      (i : Num A I) (n : Num A J) (b : Num A K) :
      D A (fun z => T (I z) (J z) (K z)) :=
    FirstJump.Coding.Internal.fitsD a.internal (parentD (Num.const _) (Num.const _) i) (Num.const _)
      (bitAtD (Num.const _) (Num.const _) i) n (Num.const _) (Num.const _) b
  apply finite_later (P:=fun i b => ∀ n, n < k → T i n b)
  · intro Γ A I J i b
    apply D.allN
    let n := Num.norm (V.last A)
    exact (n.lt (Num.const _)).imp (e i.up n b.up)
  intro i _
  exact finite_later (P:=T i) (fun n b => e (Num.const _) n b) k
    (fun _ _ => weak_cross a (kids _ _ _ _) _ _ _ _ _)

theorem ready (a : Majorant H) (d w k m : N M) : ∃ l, Ready H d w k m l := by
  apply D.ind (r:=fun m => ∃ l, Ready H d w k m l) _ _ _ m
  · apply D.exN
    exact readyD a.internal (Num.const d) (Num.const w) (Num.const k)
      (Num.norm (V.root M)).up (Num.norm (V.last (base M)))
  · exact ⟨0,fun i _ h => (lt0 i h).elim,fun _ _ _ _ => node_start a.internal _ _ _ _ _⟩
  rintro m ⟨l,v,t⟩
  obtain ⟨c,g⟩ := cut_fit a d w k m l
  obtain ⟨j,h⟩ := finite_bound (look_in l) m
  let b := plus c (S j)
  have u : ∀ i, i < m → look l i < b :=
    fun i e => tll (ltS.mpr (h i e)) (leQ _ _)
  exact ⟨extendRow m l b,inj_extend v u,fun i hi n hn =>
    node_succ a (t i hi n hn) (g b (leP _ _) i hi n hn)⟩
end MartinLR.Recovery.Signed
