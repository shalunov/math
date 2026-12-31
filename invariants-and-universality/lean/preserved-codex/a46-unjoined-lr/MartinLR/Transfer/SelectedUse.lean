import MartinLR.Transfer.SelectionGraph
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 300000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open RR.Internal RR.Internal.Cubical
namespace Reports
variable {x y z r m U X O : Real M} {i j s n t w : N M} {a b c f : Fn M}

open IU8114.Finite
variable {e : N M} {T : Real M} {E : Real M → Prop}

open MartinLR.Hyp Pool Hierarchy
open Visits.Book.Slots.Forecast.Numeric
variable {K : Real M} {G : FirstJump.AttainmentInternal.Graph M}
variable {F : Real M → M.obj} {D d u v A₀ : Real M}

namespace Selection
variable {I H J : Γ → N M} {R S₀ T' U' : Γ → Real M} {W : Γ → Fn M}
variable {h : Full K} {z₀ : Real M} {q : N M} {Y : Real M}

variable {g β : Real M → Real M} {p l : N M}

def Visible (β : Real M → Real M) (e i s : N M) (r : Real M) :=
  ∃ t, t<s ∧ Verified (β r) t ∧ ∃ y, y<s ∧ Row t e i y

def Ready (T : Real M) (β : Real M → Real M) (e i s : N M) (r : Real M) :=
  Lives T s r → Visible β e i s r

theorem local_ready (k : Reader x β) (T : Real M) (e i s : N M) :
    Local s (Ready T β e i s) := by
  intro r z a h u
  obtain ⟨t,l,v,p⟩ := h (livesL T s _ _ (fun j g => (a j g).symm) u)
  have b := k.respect a
  exact ⟨t,l,(Joint.verified_local (b.mono (ll (lo_le t)
    (le_of_lt l)))).mp v,p⟩

theorem later (T : Real M) (β : Real M → Real M) (e i : N M) (l : s≤n) (r : Real M) :
    Ready T β e i s r → Ready T β e i n r := by
  intro h p
  obtain ⟨j,a,b,y,c,d⟩ := h (fun q => p (stage_mono l r q))
  exact ⟨j,tll a l,b,y,tll c l,d⟩

theorem readyD (k : Reader x β) (T : Real M) (e i : N M) : ChoiceDef M (Ready T β e i) := by
  intro Γ A j a s r
  let p := Num.norm (V.last A)
  let q := Num.norm (V.last A.up)
  exact (stageD (RV.const _) (Num.const _) s r).neg.imp
    (D.exN ((p.lt s.up).and ((validD (k.vary r.up) p).and
      (D.exN ((q.lt s.up.up).and (Finite.rowD p.up (Num.const e) (Num.const i) q))))))

theorem readyPC (k : Reader x β) (u : TLe T x) (e : N M)
    (d : Computes (bit x) a) (v : Computes (bit x) b) (g : Computes (bit x) c) :
    Check (bit x) (fun j => Ready T β e (a j) (b j) (sample (c j))) := by
  have h : Check (bit x) (fun j => Verified (β (sample (c (lo j)))) (hi j)) := by
    apply (Joint.table_check (k.read
      (g.ap ident.left) ident.right) ident.right).congr
    intro j
    have z := agreeCyl (sample_mem (Cyl (β (sample (c (lo j)))) (hi j)))
    exact (Joint.verified_local (z.mono (lo_le _))).symm
  have f : Check (bit x) (fun j => Visible β e (a j) (b j) (sample (c j))) := by
    apply checkSome _ v
    apply h.both
    exact checkSome (rowPC ident.left.right (kon e) (d.ap ident.left.left) ident.right)
      (v.ap ident.left)
  exact ((livesPC u v g).both f.neg).neg.congr fun _ => by simp [Ready]

theorem uniform (k : Reader x β) (u : TLe T x) (h : TreeOf E T) (e : N M)
    (q : ∀ r, E r → ∀ i, ∃ y, Out (β r) e i y) :
    ∃ f, Computes (bit x) f ∧ ∀ i r, Ready T β e i (f i) r := by
  apply choose_check (P:=fun i s => ∀ r, Ready T β e i s r)
  · apply (checkEvery (T:=fun j w => Ready T β e (lo j) (hi j) (sample w))
      (readyPC k u e ident.left.left ident.left.right ident.right)
      (lastWordPC ident.right).succ).congr
    intro j
    refine ⟨fun p r => ?_,fun p _ _ => p _⟩
    exact local_ready k _ _ _ _ _ _ (fun j l => (agreeCyl (sample_mem _) j l).symm)
      (p _ (ltS.mpr (level_le _ _ ⟨r,rfl⟩)))
  intro i
  apply bounded_stage (readyD k T e i) (local_ready k _ _ _) (fun _ _ => later T β e i)
  intro r
  by_cases c : E r
  · obtain ⟨y,t,v,p⟩ := q r c i
    exact ⟨S (t+y),fun _ => ⟨t,ltS.mpr (leP _ _),v,y,ltS.mpr (leQ _ _),p⟩⟩
  have d : ¬ ∀ n, bit T (Cyl r n) = 1 := fun a => c ((h _).mpr a)
  obtain ⟨n,b⟩ := Classical.not_forall.mp d
  exact ⟨n,fun p => False.elim (b ((bit_cases _ _).resolve_left
    ((lives_iff _ _ _).mp p n (next n))))⟩


end Selection
end Reports
end MartinLR.Transfer
