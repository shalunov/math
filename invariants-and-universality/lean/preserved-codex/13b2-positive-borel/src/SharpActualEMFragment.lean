import SharpActualEMGuarded
import SharpActualEMQuantifierReturn
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A i j K O C E S W Q D F T c a L : V.obj}

/-- An internal subgraph containing the root and closed under every child.
At each quantifier its body is internally quantifier-free or has a
membership guard. There is no external bound on the number of nodes. -/
def sharpEMFragment (G : SharpEMDecoder V) (c : V.obj) : Prop :=
  ∃ L, V.sub L G.C ∧ V.mem c L ∧ ∀ p d, V.mem p L → V.mem d G.C →
    ((V.atPair G.Fl p d ∨ V.atPair G.Fr p d ∨ V.atPair G.Bdy p d) → V.mem d L) ∧
    (V.atPair G.Bdy p d →
      sharpEMNoQuantifier V G.C G.Fl G.Fr G.Bdy d ∨ sharpEMGuarded G d)

/-- All roots satisfying the condition form a set in the original model. -/
theorem sharp_actual_em_fragment_stock (G : SharpEMDecoder V) :
    ∃ H, ∀ c, V.mem c H ↔ sharpEMFragment G c := by
  have edge (u v k : Nat) : V.D (fun s => V.atPair (s u) (s v) (V.succ (s k))) := by
    have test : V.D (fun s => ∃ z, z = V.succ (s k) ∧ V.atPair (s u) (s v) z) := by
      apply D.some
      apply D.both (D.succEq V 0 (k+1))
      int16410
    exact test.congr fun _ => ⟨fun ⟨_,rfl,e⟩ => e,fun e => ⟨_,rfl,e⟩⟩
  obtain ⟨H,read⟩ := V.cut G.C
    (push G.C (push G.Fl (push G.Fr (push G.Bdy (push G.ML (push G.MR
      (push V.omega (V.env V.empty))))))))
    (fun s => ∃ L, V.sub L (s 1) ∧ V.mem (s 0) L ∧ ∀ p d, V.mem p L → V.mem d (s 1) →
      ((V.atPair (s 2) p d ∨ V.atPair (s 3) p d ∨ V.atPair (s 4) p d) → V.mem d L) ∧
      (V.atPair (s 4) p d → sharpEMNoQuantifier V (s 1) (s 2) (s 3) (s 4) d ∨
        ∃ l r k, V.mem l (s 1) ∧ V.mem r (s 1) ∧ V.mem k (s 7) ∧
          V.atPair (s 2) d l ∧ V.atPair (s 3) d r ∧
          V.atPair (s 5) l (s 8) ∧ V.atPair (s 6) l (V.succ k)))
    (by
      unfold sharpEMNoQuantifier
      int16410
      exact edge 12 2 0)
  change ∀ c, V.mem c H ↔ V.mem c G.C ∧ sharpEMFragment G c at read
  refine ⟨H,fun c => (read c).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨_,sub,cl,_⟩ := h
  exact sub _ cl

/-- It suffices to return least failures for the body edges of the
chosen subgraph. This test makes no demand on any unrelated syntax. -/
theorem sharp_actual_em_fragment_local (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A j W Q D F T)
    (ij : V.mem i j) (lc : V.sub L G.C)
    (down : ∀ p d, V.mem p L → V.mem d G.C →
      V.atPair G.Fl p d ∨ V.atPair G.Fr p d ∨ V.atPair G.Bdy p d → V.mem d L)
    (returns : ∀ p d h y, V.mem p L → V.mem d G.C → V.atPair G.Bdy p d →
      V.Map h V.omega K → sharpEMLeastFailure V W Q T d h y → V.mem y K)
    (cl : V.mem c L) (am : V.Map a V.omega K) :
    V.atPair S c a ↔ V.atPair T c a := by
  have kw := sharp_actual_em_cut_sub f g ij
  have eq := sharp_actual_em_internal_frame_codes G f.2
  have sub : V.sub L C := eq.symm ▸ lc
  have ae := (sharp_actual_em_cut_stock f _).mpr am
  apply Classical.byContradiction
  intro diff
  obtain ⟨p,h,d,x,pl,he,_,_,dl,pd,xw,_,nx,old⟩ :=
    sharp_actual_em_slice_localize G f.2 g.2 kw sub
      (fun p d pl dc => down p d pl (eq ▸ dc)) cl ae diff
  have hm := (sharp_actual_em_cut_stock f _).mp he
  have dc := lc _ dl
  obtain ⟨y,ly⟩ := sharp_actual_em_least_failure G g dc (sharp_em_map_widen hm kw) ⟨x,xw,nx⟩
  have yk := returns _ _ _ _ pl dc pd hm ly
  exact ly.2.1 (old _ yk).2

theorem sharp_actual_em_fragment (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A j W Q D F T)
    (ij : V.mem i j) (lim : ¬ ∃ z, V.mem z i ∧ i = V.succ z) (ak : V.mem A K)
    (frag : sharpEMFragment G c) (am : V.Map a V.omega K) :
    V.atPair S c a ↔ V.atPair T c a := by
  obtain ⟨L,lc,cl,rule⟩ := frag
  refine sharp_actual_em_fragment_local G f g ij lc
    (fun _ _ pl dc => (rule _ _ pl dc).1) ?_ cl am
  intro p d h y pl dc pd hm ly
  rcases (rule p d pl dc).2 pd with qf|guarded
  · exact sharp_actual_em_quantifier_return G f g ij lim ak dc qf hm ly
  · exact sharp_actual_em_guarded_return G f g ij dc guarded hm ly

end IU13B2.Dyadic.InternalTree.Loom
