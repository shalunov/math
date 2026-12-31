import MartinLR.Transfer.Fiber

/-! Uniform open certifications for countably many proposed streams. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open RR.Internal.Cubical
open RR.Internal.Consumer (splice splice_bit)
namespace Codes
open SignStream Counting
variable {o : BitOrder M} {k f : Fn M} {i j n l w e : N M} {x y z r : Real M}
  {I J T H : Γ → N M} {X Y : Γ → Real M}

def report (k f : Fn M) (e i j : N M) (r : Real M) :=
  f (cp e (cp i (cp j (Cyl r (k i)))))

def Certified (o : BitOrder M) (k f : Fn M) (z : Real M) : Defects.Reports M :=
  fun e i j w r => 3 ≤ i ∧ rank (Affine.stream k r j) i = w ∧
    ∃ n, ∀ y, guard k r z y n →
      Interior (lane j y) ∧ Miss o i j (report k f e i j r) y

theorem certifiedD (o : BitOrder M) (u : Inside k) (v : Inside f) (z) :
    Defects.Uniform (Certified o k f z) := by
  intro Γ A H I J T X e i j w r
  have b : Num A (fun a => report k f (H a) (I a) (J a) (X a)) :=
    (FnV.fixed v).call (e.cp (i.cp (j.cp (cylD r ((FnV.fixed u).call i)))))
  apply ((Num.const _).le i).and
  apply ((rankD (signD u r j) i).eq w).and
  apply D.exN
  apply allR
  let n := (Num.norm (V.last A)).up
  let y := RV.view (V.last A.up)
  exact (guardD u z r.up.up y n).imp
    ((interiorD (laneD j.up.up y)).and (missD o i.up.up j.up.up b.up.up y))

theorem same_report (k f : Fn M) (e i j) (a : Agree x y (k i)) :
    report k f e i j x = report k f e i j y := by
  rw [report,report,cyl_eq a]

theorem cert_open (o : BitOrder M) (u : Inside k) (h : Increasing k) (f : Fn M)
    (z) (e i j w) : Overt (Certified o k f z e i j w) := by
  rintro x ⟨g,b,n,v⟩
  let l := plus (k i) (plus (k (S n)) (address k j i))
  refine ⟨l,fun y a => ⟨g,?_,n,?_⟩⟩
  · rwa [←rank_agree (row_agree u h (ll (leQ _ _) (leQ _ _)) a)]
  intro t p
  rw [←same_report k f e i j (a.mono (leP _ _))]
  exact v _ (guard_local u h (fun i g => (a _ (tll g (ll (leP _ _) (leQ _ _)))).symm) p)

theorem cert_graph (v : Certified o k f z e i j w r) (g : Affine.graph k r z y) :
    Interior (lane j y) ∧ Miss o i j (report k f e i j r) y := by
  obtain ⟨_,_,n,p⟩ := v
  exact p _ (fun i j _ => g i j)

theorem certify (u : Inside k) (a : 3 ≤ i) (g : Affine.graph k r z y) (p : MartinLof x y)
    (v : Miss o i j (report k f e i j r) y) :
    Defects.Bad (Certified o k f z) e i r := by
  obtain ⟨m,b,c⟩ := interior_random (BitOrder.random_lane p j)
  let l := plus (cp j m) (lo (report k f e i j r))
  obtain ⟨n,t⟩ := regular u g p l
  refine ⟨a,j,rank (Affine.stream k r j) i,zle _,?_,a,rfl,n,?_⟩
  · rw [show (0:N M)+pow i=pow i from zp _];exact rank_bound _ _
  intro s q
  have h := t s q
  exact ⟨⟨m,by rw [←rank_agree (lane_agree j (leP _ _) h)]; exact ⟨b,c⟩⟩,
    missL _ _ _ _ _ _ (h.mono (leQ _ _)) v⟩

end Codes
end MartinLR.Transfer
