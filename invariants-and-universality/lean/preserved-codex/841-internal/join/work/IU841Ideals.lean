import IU841Geometric
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

variable {L A B X a b t : M}

theorem adjoinNull (h : d.Inputs K) (l : d.law (IU842.allY X) A)
    (aa : ap A a x) (bz : ap A b d.O) :
    ∃ c, ap A c x ∧ spec c (fun i => E i a ∨ E i b) := by
  have z := zf842 h.zf
  obtain ⟨m,c⟩ := toCuts h (allNamed h.zf X) l.1
  have lm := (c.law h (z.fullField X)).mp l
  obtain ⟨s,as'⟩ := lm.1.val (apTyped l.1.1 aa).1
  obtain ⟨u,us,hu⟩ := z.nullAdjoin (z.fullField X) lm as' (c.forward h bz (matchZero h))
  exact ⟨u,c.backward h us (c.matchAt aa as'),hu⟩

theorem subNull (h : d.Inputs K) (l : d.law (IU842.allY X) A)
    (aa : ap A a d.O) (ba : sub b a) : ap A b d.O := by
  have bx : sub b X := fun i ib => (apTyped l.1.1 aa).1 i (ba _ ib)
  obtain ⟨v,⟨nv,bv⟩,_⟩ := l.1.2 b bx
  exact numZero h nv (lawMono h (allNamed h.zf X) ((zf842 h.zf).fullField X) l bv aa ba) ▸ bv

theorem ideals (h : d.Inputs K) (hl : d.fair L) (A : M) (la : d.finite A) :
    d.Ideals L A := by
  constructor
  · rintro P Q ⟨a,az,pa⟩ ⟨b,bz,qb⟩
    obtain ⟨u,uz,hu⟩ := adjoinNull h la az bz
    exact ⟨u,uz,fun i hi => (hu i).mpr (hi.imp (pa i) (qb i))⟩
  · rintro a _ ⟨b,bz,ab⟩
    exact subNull h la bz ab
  · rintro P Q ⟨a,ba,az,pa⟩ ⟨b,bb,bz,qb⟩
    obtain ⟨u,uz,hu⟩ := adjoinNull h hl.1.1 az bz
    obtain ⟨v,bv,hv⟩ := (zf842 h.zf).fieldUnion (nativeBor h).2 ba bb
    obtain rfl := h.zf.unique hv hu
    exact ⟨v,bv,uz,fun x xc xu =>
      ⟨pa x xc fun t => xu ((hu _).mpr (.inl t)),qb x xc fun t => xu ((hu _).mpr (.inr t))⟩⟩

theorem sameMass (h : d.Inputs K) (A : M) (la : d.finite A) (a b x y : M)
    (ax : ap A a x) (by' : ap A b y) (nn : d.Null A (Data.apart (el a) (el b))) : x = y := by
  obtain ⟨c,cz,nc⟩ := nn
  obtain ⟨u,ux,hu⟩ := adjoinNull h la ax cz
  obtain ⟨v,vy,hv⟩ := adjoinNull h la by' cz
  have eq := h.zf.ext u v (fun i => by
    rw [hu,hv]
    by_cases t : E i c
    · exact ⟨fun _ => .inr t,fun _ => .inr t⟩
    · have he : E i a ↔ E i b := Classical.byContradiction fun n => t (nc i n)
      exact or_congr he Iff.rfl)
  subst v
  exact apUnique la.1 ux vy

end
end IU841.Link
