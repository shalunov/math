import FirstJump.Prescribed.Native
import RR.ModelFixedPrograms
import RR.ModelPositivePull
import RR.ModelGraph
import RR.ModelPull
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R V Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

theorem bound_graph (u : N M) :
    ∃ n, ∀ j, j < lo u → lo (look u j) < n := by
  obtain ⟨k,t⟩ := finite_bound (f:=fun j => lo (look u j))
    (graph_exists ((Num.const u).look (Num.norm (V.root M))).lo) (lo u)
  exact ⟨S k,fun j l => ltS.mpr (t j l)⟩

def Cert (B : Real M) (p : Op M) (i t w : N M) :=
  let u := p.need (cp i t)
  p.live (cp i t) ∧ ∀ j, j < lo u →
    lo (look u j) < lo w ∧ bit (join B (sample w)) (lo (look u j)) = hi (look u j)

theorem sample_join (B : Real M) (f : Computes (bit B) a) (g : Computes (bit B) b) :
    Computes (bit B) (fun i => bit (join B (sample (a i))) (b i)) := by
  have v := (compDiv (bit B)).ap g
  apply (v.right.ifz ((Computes.self (bitIn B)).ap v.left) (samplePC f v.left)).cong
  intro i
  obtain ⟨j,h|h⟩ := parity (b i)
  · simp only [h,div_even,lo_cp,hi_cp,ite_true];exact (join_spec _ _ j).1.symm
  simp only [h,div_odd,lo_cp,hi_cp,ite_eq_right nz];exact (join_spec _ _ j).2.symm

theorem cert_check (B : Real M) (p : Op M) :
    Check (bit B) (fun i => Cert B p (lo i) (lo (hi i)) (hi (hi i))) := by
  have u := (lift (o:=bit B) p.asks).ap (ident.left.pair ident.right.left)
  have v := (u.ap ident.left).look ident.right
  exact ((show Check (bit B) p.live from lift p.test).pre (ident.left.pair ident.right.left)).both
    (checkEvery (T:=fun i j => lo (look (p.need (cp (lo i) (lo (hi i)))) j) < lo (hi (hi i)) ∧
      bit (join B (sample (hi (hi i)))) (lo (look (p.need (cp (lo i) (lo (hi i)))) j)) =
        hi (look (p.need (cp (lo i) (lo (hi i)))) j))
      ((Check.lt v.left ident.left.right.right.left).both
        (Check.eq (sample_join B ident.left.right.right v.left) v.right)) u.left)

theorem join_agree (B : Real M) (h : InCyl R w) : Agree (join B R) (join B (sample w)) (lo w) := by
  intro i t
  obtain ⟨j,rfl|rfl⟩ := parity i
  · exact (join_spec B R j).1.trans (join_spec B (sample w) j).1.symm
  exact (join_spec B R j).2.trans
    ((h.same (sample_mem _) j (llt (leP j j) (llt (.inr (next _)) t))).trans
      (join_spec B (sample w) j).2.symm)

theorem cert_spec (B : Real M) (p : Op M) (i : N M) (R : Real M) :
    Hits p (graph (join B R)) i ↔ ∃ t w, Cert B p i t w ∧ InCyl R w := by
  constructor
  · rintro ⟨t,c,v⟩
    obtain ⟨n,g⟩ := bound_graph (p.need (cp i t))
    refine ⟨t,Cyl R n,⟨c,?_⟩,own _ _⟩
    intro j l
    have k := g j l
    have a : lo (look (p.need (cp i t)) j) < lo (Cyl R n) := by rw [Cyl,lo_tab];exact k
    exact ⟨a,(join_agree B (own R n) _ a).symm.trans ((graph_spec _ _).mp (v j l))⟩
  rintro ⟨t,w,⟨c,v⟩,h⟩
  exact ⟨t,c,fun j l => (graph_spec _ _).mpr ((join_agree B h _ (v j l).1).trans (v j l).2)⟩

end CohenWords.Internal
