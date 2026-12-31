import MartinLR.Transfer.SelectedUse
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

def Writes (β : Real M → Real M) (e i w y : N M) :=
  ∃ t, t<lo w ∧ Verified (β (sample w)) t ∧ Row t e i y

theorem writesPC (k : Reader x β) (e : N M) (u : Computes (bit x) a)
    (v : Computes (bit x) b) (p : Computes (bit x) c) :
    Check (bit x) (fun i => Writes β e (a i) (b i) (c i)) := by
  have h : Check (bit x) (fun j => Verified (β (sample (b (lo j)))) (hi j)) := by
    apply (Joint.table_check (k.read
      (v.ap ident.left) ident.right) ident.right).congr
    intro j
    have z := agreeCyl (sample_mem (Cyl (β (sample (b (lo j)))) (hi j)))
    exact (Joint.verified_local (z.mono (lo_le _))).symm
  exact checkSome (h.both (rowPC ident.right (kon _) (u.ap ident.left)
    (p.ap ident.left))) v.left

def Reads (β : Real M → Real M) (e i w y : N M) :=
  (∃ j, j<lo w ∧ Writes β e i w j) → y<lo w ∧ Writes β e i w y

theorem readBound (k : Reader x β) (e : N M) :
    ∃ g, Computes (bit x) g ∧ ∀ i w, Reads β e i w (g (cp i w)) := by
  suffices ∃ g, Computes (bit x) g ∧ ∀ i, Reads β e (lo i) (hi i) (g i) by
    obtain ⟨g,l,u⟩ := this
    exact ⟨g,l,fun i w => by simpa only [lo_cp,hi_cp] using u (cp i w)⟩
  apply choose_check (P:=fun i y => Reads β e (lo i) (hi i) y)
  · have h := checkSome (T:=fun i j => Writes β e (lo (lo i)) (hi (lo i)) j)
      (writesPC k e ident.left.left.left ident.left.left.right ident.right) ident.left.right.left
    have b := (Check.lt ident.right ident.left.right.left).both
      (writesPC k e ident.left.left ident.left.right ident.right)
    exact (h.both b.neg).neg.congr fun _ => by simp [Reads]
  intro i
  by_cases h : ∃ j, j<lo (hi i) ∧ Writes β e (lo i) (hi i) j
  · exact ⟨_,fun _ => h.choose_spec⟩
  exact ⟨0,fun q => (h q).elim⟩

def Total (β : Real M → Real M) (E : Real M → Prop) (e : N M) :=
  ∀ r, E r → ∃ a, Implements (β r) e a

theorem bounded (y : Reader x β) (u : PathClass x E) (q : Total β E e) :
    ∃ m g, Computes (bit x) m ∧ SignStream.Increasing m ∧
      Computes (bit x) g ∧ ∀ r, E r → ∀ a, Implements (β r) e a →
        ∀ i, a i < m i ∧ ∀ s, m i≤s → g (cp i (Cyl r s)) = a i := by
  obtain ⟨T,d,t⟩ := u
  obtain ⟨b,l,v⟩ := uniform y d t e (fun r h i => ⟨_,(q r h).choose_spec.gives i⟩)
  obtain ⟨m,c,p,h⟩ := faster l
  obtain ⟨g,f,k⟩ := readBound y e
  refine ⟨m,g,c,p,f,fun r z a b' i => ?_⟩
  have y₀ : Lives T (b i) r := (lives_iff _ _ _).mpr fun j _ hj =>
    nz (((t r).mp z j).symm.trans hj)
  obtain ⟨n,hn,o,w,hw,q'⟩ := v i r y₀
  rw [b'.read o q']
  refine ⟨tll hw (le_of_lt (h i)),fun s j => ?_⟩
  have l := ll (le_of_lt (h i)) j
  have u := y.respect
    (agreeCyl (sample_mem (Cyl r s)))
  have bound : ∀ t, t<s → (Verified (β r) t ↔
      Verified (β (sample (Cyl r s))) t) :=
    fun t a => Joint.verified_local (u.mono (ll (lo_le t) (le_of_lt a)))
  have v := k i (Cyl r s)
  unfold Reads Writes at v
  simp only [Cyl,lo_tab] at v
  obtain ⟨_,j,j',o',p'⟩ := v ⟨w,tll hw l,n,tll hn l,(bound n (tll hn l)).mp o,q'⟩
  exact (b'.read ((bound j j').mpr o') p').symm.trans (b'.read o q')


end Selection
end Reports
end MartinLR.Transfer
