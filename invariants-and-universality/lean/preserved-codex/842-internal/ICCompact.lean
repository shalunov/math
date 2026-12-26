import ICLaws

/-! Cantor compactness in the structure. The open-cover definition uses
up-directed families. -/
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {C K U i j k l n r s t : V}

def agrees (i x y : V) := ∀ a, e a i → (e a x ↔ e a y)

def covers (U K : V) := ∀ x, e x K → ∃ b, e b U ∧ e x b

def directed (U : V) :=
  (∃ u, e u U) ∧ ∀ u v, e u U → e v U → ∃ t, e t U ∧ sub u t ∧ sub v t

def directedCompact (w C K : V) := sub K C ∧
  ∀ U, directed U → (∀ u, e u U → opens w C u) → covers U K → ∃ u, e u U ∧ sub K u

def bad (U K n t : V) :=
  ∀ u, e u U → ∃ x, e x K ∧ agrees n t x ∧ ¬e x u

def forceBit (U K n t : V) :=
  ∃ u, e u U ∧ ∀ x, e x K → agrees n t x → ¬e n x → e x u

def branch (U K n t : V) :=
  sub t n ∧ bad U K n t ∧ ∀ i, e i n → (e i t ↔ forceBit U K i t)

theorem agrees.refl (x n : V) : agrees n x x := fun _ _ => Iff.rfl
theorem agrees.symm (a : agrees n s t) : agrees n t s := fun i hi => (a i hi).symm
theorem agrees.trans (a : agrees n s t) (b : agrees n t r) : agrees n s r :=
  fun i hi => (a i hi).trans (b i hi)
theorem agrees.restrict (a : agrees n s t) (i : sub j n) : agrees j s t :=
  fun _ hj => a _ (i _ hj)
theorem forceBit.change (a : agrees n s t) : forceBit U K n s ↔ forceBit U K n t :=
  ⟨fun ⟨u,eu,q⟩ => ⟨u,eu,fun _ hx tx => q _ hx (a.trans tx)⟩,
    fun ⟨u,eu,q⟩ => ⟨u,eu,fun _ hx sx => q _ hx (a.symm.trans sx)⟩⟩

namespace ZF
variable (h : ZF z w)
include h

theorem branch_step (du : directed U) (ni : N w i) (sij : succ i j)
    (b : branch U K i t) : ∃ u, branch U K j u := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨u,hu⟩ := h.sep j (fun x => e x t ∨ x = i ∧ forceBit U K i t) (by fm)
  have p : agrees i t u := by
    intro a ai
    have ne : a ≠ i := fun eq => h.irreflexive i (eq ▸ ai)
    rw [hu,sij]
    simp [ne,ai]
  have bit : e i u ↔ forceBit U K i t := by
    have nt : ¬e i t := fun a => h.irreflexive _ (b.1 _ a)
    rw [hu,sij]
    simp [nt]
  refine ⟨u,fun _ hx => ((hu _).mp hx).1,?_,?_⟩
  · intro a au
    by_cases l : forceBit U K i t
    · obtain ⟨d,du',r⟩ := l
      obtain ⟨v,vu,av,dv⟩ := du.2 a d au du'
      obtain ⟨x,xk,px,nv⟩ := b.2.1 v vu
      have ix : e i x := by
        by_contra n
        exact nv (dv _ (r _ xk px n))
      refine ⟨x,xk,?_,fun xa => nv (av _ xa)⟩
      intro m mj
      rcases (sij m).mp mj with mi|rfl
      · exact p.symm.trans px _ mi
      · exact iff_of_true (bit.mpr ⟨d,du',r⟩) ix
    · have n : ¬∀ x, e x K → agrees i t x → ¬e i x → e x a :=
        fun q => l ⟨a,au,q⟩
      simp only [not_forall] at n
      obtain ⟨x,xk,px,ix,na⟩ := n
      refine ⟨x,xk,?_,na⟩
      intro m mj
      rcases (sij m).mp mj with mi|rfl
      · exact p.symm.trans px _ mi
      · exact iff_of_false (fun y => l (bit.mp y)) ix
  · intro a aj
    rcases (sij a).mp aj with ai | rfl
    · exact (p.symm a ai).trans ((b.2.2 a ai).trans (forceBit.change (p.restrict (h.transNat ni _ ai))))
    · exact bit.trans (forceBit.change p)

theorem branch_agrees (ni : N w i) (nj : N w j)
    (si : branch U K i s) (tj : branch U K j t)
    (ki : e k i) (kj : e k j) : e k s ↔ e k t := by
  have : Nonempty V := ⟨z⟩
  by_contra bad'
  let P := fun a => e a i ∧ e a j ∧ ¬(e a s ↔ e a t)
  obtain ⟨a,_,⟨ai,aj,ne⟩,least⟩ :=
    h.subsetLeast P (by fm) ⟨k,h.natSub ni k ki,ki,kj,bad'⟩
  have p : agrees a s t := by
    intro b ba
    by_contra n
    exact least b ba ⟨h.transNat ni a ai b ba,h.transNat nj a aj b ba,n⟩
  exact ne ((si.2.2 _ ai).trans ((forceBit.change p).trans (tj.2.2 _ aj).symm))

theorem bad_path (du : directed U) (root : ¬ ∃ u, e u U ∧ sub K u) :
    ∃ x, sub x w ∧ ∀ n, N w n → bad U K n x := by
  have : Nonempty V := ⟨z⟩
  have init : branch U K z z := by
    refine ⟨sub.refl _,?_,fun i iz => (h.empty i iz).elim⟩
    intro u eu
    have notsub : ¬∀ x, e x K → e x u := fun s => root ⟨u,eu,s⟩
    simp only [not_forall] at notsub
    obtain ⟨x,xk,xu⟩ := notsub
    exact ⟨x,xk,fun i iz => (h.empty _ iz).elim,xu⟩
  have branches := h.induct (fun i => ∃ t, branch U K i t) (by fm)
    ⟨z,init⟩ (fun _ _ ni s ⟨_,b⟩ => h.branch_step du ni s b)
  obtain ⟨x,hx⟩ := h.sep w (fun i => ∃ n t, N w n ∧ branch U K n t ∧ e i t) (by fm)
  refine ⟨x,fun i ix => ((hx i).mp ix).1,?_⟩
  intro i ni u eu
  obtain ⟨s,si⟩ := branches i ni
  have ax : agrees i x s := by
    intro k ki
    refine ⟨fun kx => ?_,fun ks => (hx k).mpr ⟨h.natSub ni _ ki,i,s,ni,si,ks⟩⟩
    obtain ⟨j,t,nj,tj,kt⟩ := ((hx k).mp kx).2
    exact (h.branch_agrees ni nj si tj ki (tj.1 _ kt)).mpr kt
  obtain ⟨r,rk,p,nr⟩ := si.2.1 u eu
  exact ⟨r,rk,ax.trans p,nr⟩

theorem closedDirected (cantor : ∀ x, e x C ↔ sub x w) (ck : compact w C K) :
    directedCompact w C K := by
  obtain ⟨inc,b,ob,bb⟩ := ck
  refine ⟨inc,?_⟩
  intro U d ou cov
  by_contra root
  obtain ⟨x,sx,px⟩ := h.bad_path d root
  by_cases kx : e x K
  · obtain ⟨u,eu,xu⟩ := cov x kx
    obtain ⟨n,nn,m⟩ := (ou _ eu).2 x xu
    obtain ⟨y,yk,p,nu⟩ := px n nn u eu
    exact nu (m y (inc y yk) p)
  · obtain ⟨n,nn,m⟩ := ob.2 x ((bb _).mpr ⟨(cantor _).mpr sx,kx⟩)
    obtain ⟨u,eu⟩ := d.1
    obtain ⟨y,yk,p,_⟩ := px n nn u eu
    exact ((bb _).mp (m y (inc y yk) p)).2 yk

def away (C x n a : V) := ∀ y, e y a ↔ e y C ∧ ¬ agrees n x y

theorem awayExists (C x n : V) : ∃ a, away C x n a := by
  have : Nonempty V := ⟨z⟩
  exact h.sep C (fun y => ¬ agrees n x y) (by fm)

theorem directedClosed (cantor : ∀ x, e x C ↔ sub x w) (dc : directedCompact w C K) :
    compact w C K := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨b,hb⟩ := h.sep C (fun x => ¬ e x K) (by fm)
  refine ⟨dc.1,b,⟨fun x h => ((hb _).mp h).1,?_⟩,hb⟩
  intro x xb
  obtain ⟨cx,nk⟩ := (hb x).mp xb
  obtain ⟨p,hp⟩ := h.pow C
  obtain ⟨U,hU⟩ := h.sep p (fun a => ∃ n, N w n ∧ away C x n a) (by fm)
  have add (i a : V) (ni : N w i) (ai : away C x i a) : e a U :=
    (hU _).mpr ⟨(hp a).mpr fun y ya => ((ai _).mp ya).1,i,ni,ai⟩
  have mono {i j a b : V} (ij : sub i j) (ai : away C x i a) (bj : away C x j b) :
      sub a b := by
    intro t ta
    obtain ⟨ct,nt⟩ := (ai _).mp ta
    exact (bj _).mpr ⟨ct,fun f => nt (f.restrict ij)⟩
  have du : directed U := by
    obtain ⟨u,au⟩ := h.awayExists C x z
    refine ⟨⟨u,add z u h.zero au⟩,?_⟩
    intro a b ea eb
    obtain ⟨i,ni,ai⟩ := ((hU _).mp ea).2
    obtain ⟨j,nj,bj⟩ := ((hU _).mp eb).2
    rcases h.tri ni nj with ij|rfl|ji
    · exact ⟨b,eb,mono (h.transNat nj i ij) ai bj,sub.refl _⟩
    · exact ⟨b,eb,mono (sub.refl _) ai bj,sub.refl _⟩
    · exact ⟨a,ea,sub.refl _,mono (h.transNat ni j ji) bj ai⟩
  have ou (a : V) (ua : e a U) : opens w C a := by
    obtain ⟨i,ni,ai⟩ := ((hU _).mp ua).2
    refine ⟨fun t tt => ((ai _).mp tt).1, ?_⟩
    intro t tt
    exact ⟨i,ni,fun y cy (p : agrees i t y) =>
      (ai _).mpr ⟨cy,fun q => ((ai _).mp tt).2 (q.trans p.symm)⟩⟩
  have cv : covers U K := by
    intro y yk
    have cy := dc.1 y yk
    have diff : ∃ i, N w i ∧ ¬ agrees i x y := by
      by_contra bad'
      have yes (i : V) (ni : N w i) : agrees i x y := by
        by_contra no; exact bad' ⟨i,ni,no⟩
      have eq : x = y := by
        apply h.ext
        intro i
        by_cases ni : N w i
        · obtain ⟨j,nj,s⟩ := h.next ni
          exact yes j nj i ((s _).mpr (.inr rfl))
        · exact iff_of_false (fun ix => ni ((cantor x).mp cx _ ix))
            (fun iy => ni ((cantor y).mp cy _ iy))
      exact nk (eq.symm ▸ yk)
    obtain ⟨i,ni,ne⟩ := diff
    obtain ⟨a,ai⟩ := h.awayExists C x i
    exact ⟨a,add _ _ ni ai,(ai _).mpr ⟨cy,ne⟩⟩
  obtain ⟨a,ua,ka⟩ := dc.2 U du ou cv
  obtain ⟨i,ni,ai⟩ := ((hU _).mp ua).2
  exact ⟨i,ni,fun y cy p => (hb y).mpr ⟨cy,fun yk => ((ai _).mp (ka _ yk)).2 p⟩⟩

theorem compact_iff_directed (cantor : ∀ x, e x C ↔ sub x w) :
    compact w C K ↔ directedCompact w C K :=
  ⟨h.closedDirected cantor,h.directedClosed cantor⟩

end ZF
end IU842
