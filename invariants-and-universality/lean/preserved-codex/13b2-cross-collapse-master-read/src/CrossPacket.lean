import CrossJoin
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

open FixLabels StemCode
variable {G : Set M.obj} {H : Set V.obj} {s J t K L a q N D : M.obj} {A : Stock M}

/-- A finite graph of new labels. Agreement only asks about shared inputs. -/
def Packet (A : Stock M) (a s J L : M.obj) :=
  PairOK A s J ∧ M.Map L J (C M) ∧
  ∀ x, M.mem x J → ∀ y, M.atPair a x y → M.app L x = y

def Failure (A : Stock M) (a D : M.obj) :=
  ∃ s J L, Packet A a s J L ∧ ∀ t K, M.mem (M.ordered t K) D →
    ¬ (Compare M M.omega (C M) a s (M.sUnion (M.pair J K)) t K ∨
       Compare M M.omega (C M) L t (M.sUnion (M.pair K J)) s J)

theorem add_packet (v : Valid M a) (u : Packet A a s J L) :
    ∃ q, IU11121.Forcing.Refines (first M) q a ∧ M.sub L q := by
  let q := M.sUnion (M.pair a L)
  have eq (t) : M.mem t q ↔ M.mem t a ∨ M.mem t L := union_iff _ _ _ _
  have l : M.sub a q := fun t h => (eq t).mpr (.inl h)
  have r : M.sub L q := fun t h => (eq t).mpr (.inr h)
  obtain ⟨w,m,agree⟩ := u
  obtain ⟨sub,fin⟩ := (A.handsets _).mp w.2.1
  obtain ⟨B,h,k⟩ := v.2.2.1
  obtain ⟨U,c,d⟩ := count_union (M := M) h (finite_count fin)
  refine ⟨q,⟨?_,v,l⟩,r⟩
  refine ⟨?_,?_,⟨U,c,?_⟩,fun x hx e => l _ (v.2.2.2 x hx e)⟩
  · intro t ht
    rcases (eq _).mp ht with e|e
    · exact v.1 _ e
    obtain ⟨x,hx,rfl⟩ := m.1 _ e
    exact ⟨_,_,sub _ hx,(m.2 _ hx).1,rfl⟩
  · intro x y z hy hz
    rcases (eq _).mp hy with b|b <;> rcases (eq _).mp hz with f|f
    · exact v.2.1 _ _ _ b f
    · exact (agree x (pair_domain m f).1 y b).symm.trans (map_at m f)
    · exact (map_at m b).symm.trans (agree x (pair_domain m b).1 z f)
    · exact (map_at m b).symm.trans (map_at m f)
  · intro x
    rw [d,k]
    constructor
    · rintro (⟨y,b⟩|b)
      · exact ⟨y,l _ b⟩
      · exact ⟨_,r _ (m.2 _ b).2⟩
    · rintro ⟨y,b⟩
      exact ((eq _).mp b).imp (fun h => ⟨y,h⟩) (fun h => (pair_domain m h).1)

theorem change_labels (g : Generic (first M) G) (hp : a ∈ G) (hq : q ∈ G)
    {b : M.obj} (sub : M.sub b q) (cov : ∀ x, M.mem x K → Has M b x)
    (c : Compare M M.omega (C M) a s J t K) : Compare M M.omega (C M) b s J t K := by
  refine ⟨c.1,c.2.1,?_⟩
  intro x hx
  obtain ⟨y,hy,b',w⟩ := c.2.2 _ hx
  obtain ⟨z,d⟩ := cov _ hx
  have e := unique_value g hp b' hq (z := z) (sub _ d)
  subst z
  exact ⟨_,hy,d,w⟩

end IU13B2.Dyadic.Cross
