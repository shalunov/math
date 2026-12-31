import MartinLR.Transfer.ReportUse
import MartinLR.Transfer.CDF

/-! A total oracle procedure on prefix codes. The output is single-valued
on the admissible class, with no promise needed away from that class. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open RR.Internal RR.Internal.Cubical
namespace Reports
variable {x y z r m U X O : Real M} {i j s n t w : N M} {a b c f : Fn M}

open IU8114.Finite
variable {e : N M} {T : Real M} {E : Real M → Prop}


theorem faster (v : Computes (bit x) a) :
    ∃ b, Computes (bit x) b ∧ SignStream.Increasing b ∧ ∀ i, a i < b i := by
  let b := fun i => plus (sigma (S i) a) (S i)
  have c : Computes (bit x) (fun i => sigma (S i) a) :=
    loop (s:=fun _ i z => plus z (a i)) ident.succ (kon 0)
      (ident.right.right.add (v.ap ident.right.left))
  refine ⟨b,c.add ident.succ,fun i j h => ?_,fun i => ?_⟩
  · exact tll (strictR _ (ltS.mpr (Sle.mpr h)))
      (monoL _ (CDF.prefix_le v.1 (monoS (le_of_lt h))))
  unfold b
  rw [sigmaS v.1]
  exact llt (leQ _ _) ((show plus (sigma i a) (a i) < plus (plus (sigma i a) (a i)) (S i)
    from by simpa using strictR (plus (sigma i a) (a i)) (ltS.mpr (zle i))))

def Writes (x : Real M) (e i w y : N M) :=
  ∃ t, t<lo w ∧ Verified (join x (sample w)) t ∧ Row t e i y

theorem writesPC (x : Real M) (e : N M) (u : Computes (bit x) a)
    (v : Computes (bit x) b) (p : Computes (bit x) c) :
    Check (bit x) (fun i => Writes x e (a i) (b i) (c i)) := by
  have h : Check (bit x) (fun j => Verified (join x (sample (b (lo j)))) (hi j)) := by
    apply (Joint.table_check (Settling.oraclePC (Computes.self (bitIn x))
      (v.ap ident.left) ident.right) ident.right).congr
    intro j
    have z := agreeCyl (sample_mem (Cyl (join x (sample (b (lo j)))) (hi j)))
    exact (Joint.verified_local (z.mono (lo_le _))).symm
  exact checkSome (h.both (rowPC ident.right (kon _) (u.ap ident.left)
    (p.ap ident.left))) v.left

def Reads (x : Real M) (e i w y : N M) :=
  (∃ j, j<lo w ∧ Writes x e i w j) → y<lo w ∧ Writes x e i w y

theorem reader (x : Real M) (e : N M) :
    ∃ g, Computes (bit x) g ∧ ∀ i w, Reads x e i w (g (cp i w)) := by
  suffices ∃ g, Computes (bit x) g ∧ ∀ i, Reads x e (lo i) (hi i) (g i) by
    obtain ⟨g,l,u⟩ := this
    exact ⟨g,l,fun i w => by simpa only [lo_cp,hi_cp] using u (cp i w)⟩
  apply choose_check (P:=fun i y => Reads x e (lo i) (hi i) y)
  · have h := checkSome (T:=fun i j => Writes x e (lo (lo i)) (hi (lo i)) j)
      (writesPC x e ident.left.left.left ident.left.left.right ident.right) ident.left.right.left
    have b := (Check.lt ident.right ident.left.right.left).both
      (writesPC x e ident.left.left ident.left.right ident.right)
    exact (h.both b.neg).neg.congr fun _ => by simp [Reads]
  intro i
  by_cases h : ∃ j, j<lo (hi i) ∧ Writes x e (lo i) (hi i) j
  · exact ⟨_,fun _ => h.choose_spec⟩
  exact ⟨0,fun q => (h q).elim⟩

def Total (x : Real M) (E : Real M → Prop) (e : N M) :=
  ∀ r, E r → ∃ a, Implements (join x r) e a

theorem bounded (u : PathClass x E) (q : Total x E e) :
    ∃ m g, Computes (bit x) m ∧ SignStream.Increasing m ∧
      Computes (bit x) g ∧ ∀ r, E r → ∀ a, Implements (join x r) e a →
        ∀ i, a i < m i ∧ ∀ s, m i≤s → g (cp i (Cyl r s)) = a i := by
  obtain ⟨T,d,t⟩ := u
  obtain ⟨b,l,v⟩ := uniform d t e (fun r h i => ⟨_,(q r h).choose_spec.gives i⟩)
  obtain ⟨m,c,p,h⟩ := faster l
  obtain ⟨g,f,k⟩ := reader x e
  refine ⟨m,g,c,p,f,fun r z a b' i => ?_⟩
  have y : Lives T (b i) r := (lives_iff _ _ _).mpr fun j _ hj =>
    nz (((t r).mp z j).symm.trans hj)
  obtain ⟨n,hn,o,w,hw,q'⟩ := v i r y
  rw [b'.read o q']
  refine ⟨tll hw (le_of_lt (h i)),fun s j => ?_⟩
  have l := ll (le_of_lt (h i)) j
  have u := Energy.join_agree (x:=x) (y:=x) (fun _ _ => rfl)
    (agreeCyl (sample_mem (Cyl r s)))
  have bound : ∀ t, t<s → (Verified (join x r) t ↔
      Verified (join x (sample (Cyl r s))) t) :=
    fun t a => Joint.verified_local (u.mono (ll (lo_le t) (ll (le_of_lt a) (leP _ _))))
  have v := k i (Cyl r s)
  unfold Reads Writes at v
  simp only [Cyl,lo_tab] at v
  obtain ⟨_,j,j',o',p'⟩ := v ⟨w,tll hw l,n,tll hn l,(bound n (tll hn l)).mp o,q'⟩
  exact (b'.read ((bound j j').mpr o') p').symm.trans (b'.read o q')

end Reports
end MartinLR.Transfer
