import F223Push
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
variable {X Y' E' : N M → Prop} {i' j' a₀ b₀ l t₀ s : N M} {f g p q : Fn M}
variable {i₀ j₀ w₀ : N M} {P R : Real M → Prop}
variable {Z Z' : N M → Prop} {A₁ B₁ C₁ : N M → N M → Prop}

def blocks (X : N M → Prop) (U : N M → N M → Prop) (i : N M) :=
  X (lo i) ∧ U (lo i) (hi i)
def grid (X Y : N M → Prop) := blocks X (fun _ => Y)
def finite (X : N M → Prop) := LocalPred M X ∧ Bounded X

theorem finite_card (a : finite X) : IU821FO.Card X (count X) := counted a.1 a.2

theorem grid_fin (a : finite X) (b : finite Y') : finite (grid X Y') := by
  obtain ⟨i,u⟩ := a.2
  obtain ⟨j,v⟩ := b.2
  refine ⟨fun e => (a.1 e.lo).and (b.1 e.hi),cp i j,fun k z => ?_⟩
  have l := bound_cp (u _ z.1) (v _ z.2)
  rwa [unpair] at l

theorem flip_pair (a : IU821FO.Card (blocks X A₁) m) (e : ∀ i j,
    X i ∧ A₁ i j ↔ Y' j ∧ B₁ j i) : IU821FO.Card (blocks Y' B₁) m := by
  let f := fun i : N M => cp (hi i) (lo i)
  have z (i) : f (f i) = i := by simp only [f,lo_cp,hi_cp,unpair]
  have s (i) : blocks X A₁ i ↔ blocks Y' B₁ (f i) := by
    simp only [f,blocks,lo_cp,hi_cp,e]
  apply a.map (f:=f) (graph_exists (by unfold f; fd))
    (fun i j _ _ v => (z i).symm.trans ((congrArg f v).trans (z j)))
  intro k
  exact ⟨fun v => ⟨f k,(s _).mpr (by rwa [z]),z k⟩,fun ⟨_,t,d⟩ => d ▸ (s _).mp t⟩

theorem blocks_le (ad : AD M) (d : LocalPred M X) (p : SeqDef M A₁) (q : SeqDef M B₁)
    (a : IU821FO.Card (blocks X A₁) m) (b : IU821FO.Card (blocks X B₁) n)
    (s : ∀ i, X i → Embeds (A₁ i) (B₁ i)) : m ≤ n := by
  obtain ⟨z,h⟩ := uniform ad d p q s
  let f := fun j => cp (lo j) (IU821FO.row M z (lo j) (hi j))
  have t : Inside f := by
    let j := Num.norm (V.root M)
    exact graph_exists (j.lo.cp ((rowD (V.const z) j.lo).call j.hi))
  apply a.le b t
  · intro i u
    simp only [f,blocks,lo_cp,hi_cp]
    exact ⟨u.1,(h _ u.1).1 _ u.2⟩
  intro i j u v e
  obtain ⟨k,w⟩ := cp_inj e
  have y := u.2
  rw [k] at y w
  have g := (h _ v.1).2 _ _ y v.2 w
  exact (unpair _).symm.trans ((congr (congrArg cp k) g).trans (unpair _))

def merge (U V : N M → N M → Prop) (i : N M) := points (U i) (V i)

theorem mergeD (p : SeqDef M A₁) (q : SeqDef M B₁) : SeqDef M (merge A₁ B₁) :=
  fun i j => ((j.lo.eq (Num.const _)).and (p i j.hi)).or
    ((j.lo.eq (Num.const _)).and (q i j.hi))

theorem points_card (a : IU821FO.Card X m) (b : IU821FO.Card Y' n) :
    IU821FO.Card (points X Y') (plus m n) :=
  (endpoint_card a 0).add (endpoint_card b 1)
    (fun _ a b => nz (b.1.symm.trans a.1)) (fun _ => Iff.rfl)

def stamp (u i : N M) := cp (lo i) (cp u (hi i))
theorem stamp_in (u : N M) : Inside (stamp u) := by
  let i := Num.norm (V.root M)
  exact graph_exists (i.lo.cp ((Num.const _).cp i.hi))

theorem stamp_inj (h : stamp n i₀ = stamp m j₀) : n = m ∧ i₀ = j₀ := by
  obtain ⟨a,b⟩ := cp_inj h
  obtain ⟨k,t⟩ := cp_inj b
  exact ⟨k,(unpair _).symm.trans ((congr (congrArg cp a) t).trans (unpair _))⟩

theorem stamped (u : N M) (a : IU821FO.Card (blocks X A₁) m) :
    IU821FO.Card (blocks X (fun i => endpoint (A₁ i) u)) m := by
  apply a.map (stamp_in u) (fun _ _ _ _ k => (stamp_inj k).2)
  intro t
  constructor
  · rintro ⟨v,e,y⟩
    refine ⟨cp (lo t) (hi (hi t)),by simp only [blocks,lo_cp,hi_cp,v,y,and_self],?_⟩
    simp only [stamp,lo_cp,hi_cp,←e,unpair]
  rintro ⟨i,h,rfl⟩
  simp only [blocks,endpoint,stamp,lo_cp,hi_cp,true_and]
  exact h

theorem blocks_add (a : IU821FO.Card (blocks X A₁) m) (b : IU821FO.Card (blocks X B₁) n) :
    IU821FO.Card (blocks X (merge A₁ B₁)) (plus m n) := by
  apply (stamped 0 a).add (stamped 1 b)
    (fun _ h k => nz (k.2.1.symm.trans h.2.1))
  intro i
  exact and_or_left

theorem blocks_eq (ad : AD M) (d : LocalPred M X) (p : SeqDef M A₁) (q : SeqDef M B₁)
    (a : IU821FO.Card (blocks X A₁) m) (b : IU821FO.Card (blocks X B₁) n)
    (s : ∀ i, X i → ∃ k, IU821FO.Card (A₁ i) k ∧ IU821FO.Card (B₁ i) k) : m = n := by
  apply anti (blocks_le ad d p q a b _) (blocks_le ad d q p b a _)
  · intro i u
    obtain ⟨_,e,t⟩ := s i u
    exact (embeds_iff e t).mpr (refl _)
  intro i u
  obtain ⟨_,e,t⟩ := s i u
  exact (embeds_iff t e).mpr (refl _)

end IU223FO.Fixed
