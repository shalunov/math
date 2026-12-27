import IU13B1Uniform
import IUBankProjection
/-! Ground bounds for every positive row of a relation in the extension.
Thin only the conditions that already witness a positive value. No name
for a total function or forcing statement about totality is required. -/
namespace IU13B1.Reflection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {M : ZFCModel.{u}} {a i x y b S f F : M.obj}
variable {P L D U : M.obj} {G : M.obj → Prop}

def witness (M : ZFCModel.{u}) (P L D i q x : M.obj) :=
  ∃ p v, M.mem p P ∧ M.atPair L q p ∧ v = M.ordered i p ∧ M.atPair D v x

theorem small_choices (cc : chain M P L) (hu : M.sub U P) (anti : Bank13B2.anti M P L U)
    (ok : ∀ q, M.mem q U → ∃ x, M.mem x M.omegaTwo ∧ witness M P L D i q x) :
    ∃ b, M.mem b M.omegaTwo ∧
      ∀ q, M.mem q U → ∃ x, M.mem x b ∧ witness M P L D i q x := by
  obtain ⟨R,r⟩ := M.relate U M.omegaTwo (push P (push L (push D (M.env i))))
    (fun s => witness M (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
    (by unfold witness; int16410)
  obtain ⟨g,m,k⟩ := select r ok
  obtain ⟨b,hb,t⟩ := bounded_map (cc _ hu anti) m
  exact ⟨b,hb,fun q h => ⟨_,t _ h,k q h⟩⟩

def existsRow (M : ZFCModel.{u}) (D i p : M.obj) :=
  ∃ v x, v = M.ordered i p ∧ M.mem x M.omegaTwo ∧ M.atPair D v x

theorem ground_bounds (o : OrderOn M P L) (cc : chain M P L) (D : M.obj) :
    ∃ B, M.Map B M.omegaTwo M.omegaTwo ∧
      ∀ G, Meets M P L G → ∀ i, M.mem i M.omegaTwo →
        (∃ p, G p ∧ existsRow M D i p) →
        ∃ x, M.mem x (M.app B i) ∧ ∃ p, G p ∧ M.atPair D (M.ordered i p) x := by
  obtain ⟨A,a⟩ := M.relate M.omegaTwo P (push M.omegaTwo (M.env D))
    (fun s => ∃ v x, v = M.ordered (s 0) (s 1) ∧ M.mem x (s 2) ∧ M.atPair (s 3) v x)
    (by int16410)
  change M.Rel M.omegaTwo P A (existsRow M D) at a
  obtain ⟨H,h,k⟩ := thin_family o M.omegaTwo A
  obtain ⟨R,r⟩ := M.relate M.omegaTwo M.omegaTwo
    (push H (push P (push L (M.env D))))
    (fun s => ∀ U q, M.atPair (s 2) (s 0) U → M.mem q U → ∃ x, M.mem x (s 1) ∧
      witness M (s 3) (s 4) (s 5) (s 0) q x) (by unfold witness; int16410)
  change M.Rel M.omegaTwo M.omegaTwo R (fun i b => ∀ U q, M.atPair H i U →
    M.mem q U → ∃ x, M.mem x b ∧ witness M P L D i q x) at r
  obtain ⟨B,m,u⟩ := select r (fun i hi => by
    have l := k i hi
    obtain ⟨b,hb,t⟩ := small_choices (D := D) (i := i) cc
      (fun q hq => (l.1 q hq).1) l.2.1 (fun q hq => by
        obtain ⟨_,p,hp,ip,qp⟩ := l.1 q hq
        obtain ⟨v,x,e,hx,y⟩ := (a.2 _ _ hi hp).mp ip
        exact ⟨x,hx,p,v,hp,qp,e,y⟩)
    refine ⟨b,hb,?_⟩
    intro U q p hq
    rw [← map_at h p] at hq
    exact t _ hq)
  refine ⟨B,m,?_⟩
  rintro G hg i hi ⟨q,hq,v⟩
  obtain ⟨p,hp,d⟩ := (agrees o hg (k i hi)).mp
    ⟨q,hq,(a.2 _ _ hi (hg.inside _ hq)).mpr v⟩
  obtain ⟨x,t,y,_,z,w,rfl,s⟩ := u i hi _ _ (h.2 i hi).2 d
  exact ⟨x,t,y,hg.weak _ _ hp z w,s⟩

end IU13B1.Reflection
