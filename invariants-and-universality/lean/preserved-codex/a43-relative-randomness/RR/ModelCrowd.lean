import RR.ModelRays
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

variable {U V : Real M → Prop} {r : Rays M} {X : Γ → Real M} {J : Γ → N M}

theorem Rays.modulus (r : Rays M) (m n : N M) :
    ∃ k, ∀ i, i < m → ∀ j, j < n → r.f i j < k := by
  let t := Num.norm (V.root M)
  have d : Inside (fun z => r.f (lo z) (hi z)) := graph_exists (r.defn t.lo t.hi)
  obtain ⟨k,l⟩ := finite_bound d (cp (plus m n) 0)
  refine ⟨S k,fun i hi j hj => ltS.mpr ?_⟩
  have e : cp i j < cp (plus m n) 0 := by
    apply cp_lt
    rw [p0]
    exact llt (monoL _ (.inr hi)) (strictR _ hj)
  simpa only [lo_cp,hi_cp] using l (cp i j) e

theorem Rays.prefixes (r : Rays M) (m n : N M) :
    ∃ k, ∀ i, i < m → ∀ x y, Agree x y k → Agree (r.act i x) (r.act i y) n := by
  obtain ⟨k,t⟩ := r.modulus m n
  refine ⟨k,fun i h x y a j b => ?_⟩
  rw [r.rule,r.rule]
  exact a _ (t i h j b)

def crowd (r : Rays M) (m : N M) (U : Real M → Prop) (x : Real M) :=
  m < tally (fun i => U (r.act i x)) (eight m)

theorem crowdD (r : Rays M) (m : N M) (d : ChoiceDef M P) (j : Num A J) (a : RV A X) :
    D A (fun z => crowd r m (P (J z)) (X z)) :=
  (Num.const _).lt (tallyD (P:=fun z i => P (J z) (r.act i (X z)))
    (d j.up (r.actD (Num.norm (V.last _)) a.up)) (Num.const _))

theorem crowdR (r : Rays M) (m : N M) (u : Region M U) : Region M (crowd r m U) :=
  fun a => crowdD r m (P:=fun _ => U) (fun _ x => u x) (Num.const 0) a

theorem crowd_mono (r : Rays M) (m : N M) (u : Region M U) (v : Region M V)
    (h : ∀ x, U x → V x) (x : Real M) (t : crowd r m U x) : crowd r m V x :=
  tll t (tally_mono (fun i => u (r.actD i (RV.const _)))
    (fun i => v (r.actD i (RV.const _))) (fun _ _ => h _))

theorem crowd_local (r : Rays M) (m : N M) (u : Region M U) (l : Local n U) :
    ∃ k, Local k (crowd r m U) := by
  obtain ⟨k,t⟩ := r.prefixes (eight m) n
  refine ⟨k,fun x y a v => tll v ?_⟩
  exact tally_mono (fun i => u (r.actD i (RV.const _))) (fun i => u (r.actD i (RV.const _)))
    (fun i b => l _ _ (t i b x y a))

def spill (m k : N M) (U : Real M → Prop) (x : Real M) :=
  crowd (west M) m U x ∨ crowd (north M) k U x ∨
  ∃ i, i < eight m ∧ crowd (north M) k U ((west M).act i x)

theorem spillD (m k : N M) (d : ChoiceDef M P) (j : Num A J) (a : RV A X) :
    D A (fun z => spill m k (P (J z)) (X z)) := by
  apply D.or (crowdD _ _ d j a)
  apply D.or (crowdD _ _ d j a)
  apply D.exN
  let i := Num.norm (V.last A)
  exact (i.lt (Num.const _)).and (crowdD _ _ d j.up ((west M).actD i a.up))

theorem spillR (m k : N M) (u : Region M U) : Region M (spill m k U) :=
  fun a => spillD m k (P:=fun _ => U) (fun _ x => u x) (Num.const 0) a

theorem spill_mono (m k : N M) (u : Region M U) (v : Region M V)
    (h : ∀ x, U x → V x) (x : Real M) : spill m k U x → spill m k V x := by
  rintro (t|t|⟨i,b,t⟩)
  · exact .inl (crowd_mono _ _ u v h x t)
  · exact .inr (.inl (crowd_mono _ _ u v h x t))
  exact .inr (.inr ⟨i,b,crowd_mono _ _ u v h _ t⟩)

theorem spill_local (m k : N M) (u : Region M U) (l : Local n U) :
    ∃ j, Local j (spill m k U) := by
  obtain ⟨a,t⟩ := crowd_local (west M) m u l
  obtain ⟨b,w⟩ := crowd_local (north M) k u l
  obtain ⟨c,v⟩ := (west M).prefixes (eight m) b
  refine ⟨plus a (plus b c),?_⟩
  rintro x y q (p|p|⟨i,e,p⟩)
  · exact .inl (t x y (q.mono (leP _ _)) p)
  · exact .inr (.inl (w x y (q.mono (ll (leP _ _) (leQ _ _))) p))
  exact .inr (.inr ⟨i,e,w _ _ (v i e x y (q.mono (ll (leQ _ _) (leQ _ _)))) p⟩)

end Shift
end Lottery
end Listing
end RR.Internal
