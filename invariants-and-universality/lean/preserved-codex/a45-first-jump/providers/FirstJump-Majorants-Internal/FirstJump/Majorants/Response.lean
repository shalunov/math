import FirstJump.Majorants.Persistence
import RR.ModelCubePayoff
/-! Genuine internal dyadic responses. The chart used for an input is
the monograph's chart of its rational atom. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Majorants.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal Computes Consumer Chart Rounding Energy Cubical
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {X Y : Γ → Real M}
variable {m n x y z w a c h d l r s t p q : N M} {E b U Z α β : Real M} {f g : Fn M}


def slot (h : N M) (x : Real M) (m : N M) := cp h (Cyl x m)
def chartAt (x : N M) := Chart.record (rational x)

def replyAt (E b : Real M) (n x i : N M) :=
  if ev (lo (hi i)) ≤ n then mass E b (chartAt x) (lo i) n (sample (hi i)) (lo (hi i)) else 0

def operator (E b : Real M) (r : N M) := replyAt E b (lo r) (lo (hi r)) (hi (hi r))

theorem operator_inside (E b : Real M) : Inside (operator E b) := by
  let t := Num.norm (V.root M)
  let m := t.hi.hi.hi.lo
  exact graph_exists (Num.cond ((m.add m).le t.lo)
    (massD E (RV.const _) (chartD (rationalD t.hi.lo)) t.hi.hi.lo t.lo (sampleD t.hi.hi.hi) m)
    (Num.const _))

theorem operator_total (E b : Real M) : totalBox (operator E b) := by
  intro n x _ i _
  simp only [stageMap,operator,lo_cp,hi_cp,replyAt]
  split
  · apply mass_cap;assumption
  exact zle _

theorem reply_eq (E b : Real M) (h x : N M) (a : Real M) (v : ev m ≤ n) :
    stageMap (operator E b) n (cp x (slot h a m)) = mass E b (chartAt x) h n a m := by
  simp only [stageMap,operator,slot,replyAt,lo_cp,hi_cp,show lo (Cyl a m) = m from lo_tab _ _,
    ite_eq_left v]
  exact (mass_copy _ _ _ _ _ (agreeCyl (a:=a) (n:=m) (sample_mem _))).symm

theorem rational_near (v : Box n (pow n) x) (e : a < n) (p : N M) :
    Near (lo (rational x (cp a p))) (hi (rational x (cp a p))) p (look x a) n := by
  have d : lo x = n := (congrArg lo v.1.symm).trans (lo_tab _ _)
  have u : atom x a = look x a := by
    rw [atom,numerator,d,ite_eq_left e,ite_eq_left (v.2 _ e)]
  have s := rational_span x a p
  rw [u,d] at s
  exact ⟨ll s.1 (leP _ _),ll s.2 (leP _ _)⟩

theorem token_rational (v : Box n (pow n) x) (u : Token x n a l p) (h : l ≤ n) :
    bit (chartAt x) a = 1 := by
  obtain ⟨j,_,_,w,r⟩ := u
  have i : lo a < n := tll (ltS.mpr (leP _ _)) (ll j h)
  have y : probeDepth p (Chart.exponent a) < n :=
    tll (ltS.mpr (ll (leQ _ _) (leQ _ _))) (ll j h)
  exact certified (rational_brackets _) w r rfl (.inr y) (rational_near v i _)

theorem read_block (v : Brackets g) (r : N M) :
    ∃ l, ∀ {f : Fn M} {n z t : N M}, block f g n z l → t < places n →
      Reads (Chart.record g) (chartAt (look z t)) r := by
  let P := fun i p => bit (Chart.record g) i = 1 → debt g i p < credit g i p
  have q : SeqDef M P :=
    fun i p => ((bitD (RV.const _) i).eq (Num.const _)).imp (Chart.costD v.inside i p)
  have a (i : N M) (_ : i < r) : ∃ p, P i p := by
    by_cases d : bit (Chart.record g) i = 1
    · obtain ⟨p,u⟩ := (recorded v.inside i).mp d
      exact ⟨p,fun _ => u⟩
    exact ⟨0,fun t => (d t).elim⟩
  obtain ⟨w,s⟩ := finite_witness q r a
  have y : Inside (fun i => needDepth i (look w i)) :=
    let t := Num.norm (V.root M)
    graph_exists (needDepthD t ((Num.const _).look t))
  obtain ⟨l,j⟩ := finite_bound y r
  exact ⟨l,fun h b i e k => token_rational (h.2.1.1 _ b)
    (token_complete h b (s i e k) (j i e) (refl _)) h.1⟩

theorem lower_block (E b : Real M) (h : N M) (a : Real M) (v : Brackets g) (d : ev m ≤ r) :
    ∃ l, ∀ {n z : N M}, r ≤ n → block (operator E b) g n z l →
      ∀ t, t < places n →
      stretch (mass E b (Chart.record g) h r a m) n ≤
        stretch (stageMap (operator E b) n (cp (look z t) (slot h a m))) r := by
  obtain ⟨k,w⟩ := persistent (E:=E) (b:=b) (h:=h) r
  obtain ⟨l,p⟩ := read_block v k
  refine ⟨l,fun u s t e => ?_⟩
  rw [reply_eq E b h _ a (ll d u)]
  exact mass_mono u (w (fun _ _ => rfl) (p s e)) a d

end FirstJump.Majorants.Internal
