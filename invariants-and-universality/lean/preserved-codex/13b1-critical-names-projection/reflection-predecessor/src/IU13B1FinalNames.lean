import IU13B1Array

namespace IU13B1.Names
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU16410.ZFCModel.Columns13B1
open IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)

theorem final_name (e : Inclusion M (extension A g)) (same : ∀ x, e.j x = check A g x)
    {Z : (extension A g).obj}
    (z : output (extension A g) (e.j M.omegaTwo) (e.j M.omegaOne) (extension A g).omega Z) :
    ∃ N W, M.Map N M.omegaTwo W ∧ evaluated e (fun p => p ∈ G) N M.omegaTwo Z := by
  obtain ⟨I,h⟩ := M.cartesian M.omegaOne M.omega
  obtain ⟨R,r⟩ := flatten_bits e h z
  obtain ⟨_,_,D,t⟩ := MeasureRows.rows A g R M.omegaTwo I
  obtain ⟨U,u⟩ := M.cartesian I A.carrier
  obtain ⟨N,m,v⟩ := transpose A U D u
  refine ⟨N,_,m,z,?_⟩
  intro b hb i hi n hn
  have j := (product_entry h _ _).mpr ⟨hi,hn⟩
  rw [r _ hb _ hi _ hn,same,same,t _ hb _ j]
  unfold Bank13B2.read
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  exact (v _ hb _ j _ ((A.valid p).mpr (g.valid p hp))).symm

/-- With the unaltered filter, construct all four ground names. No
names of the restricted relation or of the restricted code list are inputs. -/
theorem restrictions (e : Inclusion M (extension A g)) (same : ∀ x, e.j x = check A g x)
    {T D : M.obj} (it : Iteration M A.carrier A.edges T D)
    (cc : Bank13B2.chain M A.carrier A.edges)
    (hg : Meets M A.carrier A.edges (fun p => p ∈ G))
    (B Y C : (extension A g).obj)
    (z : output (extension A g) (e.j M.omegaTwo) (e.j M.omegaOne) (extension A g).omega B)
    (inc : increasing e B)
    (c : (extension A g).Map C ((extension A g).power (extension A g).omega)
      ((extension A g).power (extension A g).omega)) :
    ∃ V S, M.Map V M.omegaTwo M.omegaTwo ∧ Reflection.Stationary M S ∧
      (∀ a, M.mem a S ↔ M.mem a M.omegaTwo ∧ closedUnder M V a ∧ M.Cofinality M.omegaOne a) ∧
      ∀ a, M.mem a S → ∀ Q, Cut M A.carrier a Q →
        Meets M Q A.edges (fun p => p ∈ G ∧ M.mem p Q) ∧
        ∀ (E : ZFCModel.{0}) (f : Inclusion M E) (j : Inclusion E (extension A g)),
          (∀ x, j.j (f.j x) = e.j x) → ∀ H, (∀ p, M.mem p Q → (E.mem (f.j p) H ↔ p ∈ G)) →
          earlier e B a j → ∃ R L, E.Rel (E.power E.omega) (E.power E.omega) R
            (fun v w => (extension A g).atPair Y (j.j v) (j.j w)) ∧
            E.Map L (E.power E.omega) (E.power E.omega) ∧
            ∀ v, E.mem v (E.power E.omega) → j.j (E.app L v) = (extension A g).app C (j.j v) := by
  obtain ⟨X,W,K,U,t⟩ := make_table e Y z c
  obtain ⟨_,_,mx,vx⟩ := final_name A g e same t.left
  obtain ⟨_,_,mw,vw⟩ := final_name A g e same t.right
  obtain ⟨_,_,mk,vk⟩ := final_name A g e same t.labels
  obtain ⟨_,_,mu,vu⟩ := final_name A g e same t.flags
  obtain ⟨V,S,m,s,eq,u⟩ := stationary_restrictions it cc mx mw mk mu
  refine ⟨V,S,m,s,eq,?_⟩
  intro a ha Q q
  obtain ⟨r,p⟩ := u _ ha _ q _ hg
  exact ⟨r,p _ e _ _ _ _ _ _ _ t inc c vx vw vk vu⟩

end IU13B1.Names
