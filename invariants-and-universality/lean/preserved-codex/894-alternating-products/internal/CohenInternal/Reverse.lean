import CohenInternal.AllCategory
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open IU823FO.Machine (Smallest)

/-- A padded certificate for output bit i. Its own index bounds the
positions queried. This allows a single horizon for both time and use. -/
def Evidence (p : Op M) (B R : Real M) (i z : N M) :=
  let y := cp (cp i (lo z)) (lo (hi z))
  p.live y ∧ ∀ j, j < lo (p.need y) →
    lo (look (p.need y) j) < z ∧
      bit (join B R) (lo (look (p.need y) j)) = hi (look (p.need y) j)

theorem evidenceD (p : Op M) (B R : Real M) (i : Num C I) (z : Num C J) :
    D C (fun t => Evidence p B R (I t) (J t)) := by
  let y := (i.cp z.lo).cp z.hi.lo
  let h := (FnV.fixed p.asks.1).call y
  apply D.and (p.test.localPred y)
  apply D.allN
  let j := Num.norm (V.last C)
  let u := h.up.look j
  exact (j.lt h.lo.up).imp ((u.lo.lt z.up).and
    ((bitD (RV.const (join B R)) u.lo).eq u.hi))

theorem evidence_iff (p : Op M) (B R : Real M) (i b : N M) :
    (∃ z, lo z = b ∧ Evidence p B R i z) ↔ Hits p (graph (join B R)) (cp i b) := by
  constructor
  · rintro ⟨z,rfl,a,u⟩
    exact ⟨lo (hi z),a,fun j t => (graph_spec _ _).mpr (u j t).2⟩
  rintro ⟨t,a,u⟩
  obtain ⟨k,h⟩ := bound_graph (p.need (cp (cp i b) t))
  refine ⟨cp b (cp t k),lo_cp _ _,?_⟩
  simp only [Evidence,lo_cp,hi_cp]
  exact ⟨a,fun j l => ⟨tll (h j l) (ll (cpR _ _) (cpR _ _)),(graph_spec _ _).mp (u j l)⟩⟩

theorem Evidence.transfer {B' R' : Real M} (v : Evidence p B R i w) (u : w ≤ n)
    (a : Agree B B' n) (b : Agree R R' n) : Evidence p B' R' i w := by
  refine ⟨v.1,fun j l => ?_⟩
  obtain ⟨k,h⟩ := v.2 j l
  exact ⟨k,(join_prefix a b _ (tll k u)).symm.trans h⟩

def Writes (p : Op M) (B R : Real M) (d w : N M) :=
  ∀ i, i < lo w → ∃ z, z < d ∧ Smallest (Evidence p B R i) z ∧ lo z = bool (look w i)

theorem Writes.transfer {B' R' : Real M} (v : Writes p B R n w) (u : n ≤ m)
    (a : Agree B B' n) (b : Agree R R' n) : Writes p B' R' m w := by
  intro i l
  obtain ⟨z,k,h,t⟩ := v _ l
  refine ⟨z,tll k u,⟨h.1.transfer (.inr k) a b,fun j y e => h.2 j y ?_⟩,t⟩
  exact e.transfer (.inr (IU823FO.trans y k)) (fun _ l => (a _ l).symm) (fun _ l => (b _ l).symm)

theorem Writes.monotone (v : Writes p B R n w) (u : n ≤ m) : Writes p B R m w :=
  v.transfer u (fun _ _ => rfl) (fun _ _ => rfl)

theorem Writes.unique {v : N M} (b : Writes p B R n w) (a : Writes p B R m v)
    (s : Level k w) (t : Level k v) : w = v := by
  obtain ⟨X,rfl⟩ := s
  obtain ⟨Y,rfl⟩ := t
  apply cyl_eq
  intro i l
  obtain ⟨z,_,u,c⟩ := b i (by rwa [Cyl,lo_tab])
  obtain ⟨y,_,r,d⟩ := a i (by rwa [Cyl,lo_tab])
  rw [Cyl,look_tab (bitIn X) l,bit_bool] at c
  rw [Cyl,look_tab (bitIn Y) l,bit_bool] at d
  exact c.symm.trans ((congrArg lo (u.eq r)).trans d)

theorem writes_true (u : run p (graph (join B R)) = graph Z) (k : N M) :
    ∃ d, Writes p B R d (Cyl Z k) := by
  have v (i) : ∃ z, Evidence p B R i z := by
    have t : Hits p (graph (join B R)) (cp i (bit Z i)) := by
      rw [← run_spec,u,graph_pair]
    obtain ⟨z,_,e⟩ := (evidence_iff _ _ _ _ _).mpr t
    exact ⟨_,e⟩
  have g : Inside (fun i => minim (Evidence p B R i)) :=
    graph_exists (minD (evidenceD p B R (Num.norm (V.root M)).up (Num.norm (V.last _))))
  obtain ⟨m,b⟩ := finite_bound g k
  refine ⟨S m,fun i l => ?_⟩
  rw [Cyl,lo_tab] at l
  have s := min_spec (P:=Evidence p B R i) (fun z => evidenceD p B R (Num.const _) z) (v i)
  refine ⟨_,ltS.mpr (b i l),s,?_⟩
  have q := (evidence_iff p B R i _).mp ⟨_,rfl,s.1⟩
  rw [← run_spec,u,graph_pair] at q
  rw [Cyl,look_tab (bitIn Z) l,bit_bool]
  exact q.symm

end CohenWords.Internal
