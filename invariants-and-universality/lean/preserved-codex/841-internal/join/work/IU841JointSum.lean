import IU841SquareRead
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}

open Data (layer)
variable {h : d.Inputs K} {n : NatI h.zf} {u v : NatI h.zf → Money h.zf}

open IU842 (mass)
variable {T A B : M}
variable {P p t U V W J R : M}


def Small (d : Data M) (R : M) := ∀ a, ap R d.C a → le a d.I

theorem smallBelow (h : d.Inputs K) (lr : d.raw R) (sr : Small d R)
    (ax : ap R A x) : le x d.I := by
  obtain ⟨u,⟨_,cu⟩,_⟩ := lr.1.2 d.C (subRefl d.C)
  have b := lawMono h (allNamed h.zf d.C) ((zf842 h.zf).fullField d.C)
    lr ax cu (apTyped lr.1.1 ax).1
  intro i j k xj ik
  obtain ⟨l,⟨_,ul⟩,_⟩ := (apTyped lr.1.1 cu).2.1.2 i
    (apTyped (apTyped lr.1.1 ax).2.1.1 xj).1
  exact fun _ e => sr _ cu _ _ _ ul ik _ (b _ _ _ xj ul _ e)

theorem readsMono (h : d.Inputs K) (lr : d.raw R)
    (sub' : sub U V) (ef : ReadsSections d p t R U f) (eg : ReadsSections d p t R V g)
    (x a b : M) (xa : ap f x a) (xb : ap g x b) : le a b := by
  obtain ⟨A,aa,ar⟩ := (ef.2 _ _ (apTyped ef.1.1 xa).1).mp xa
  obtain ⟨B,bb,br⟩ := (eg.2 _ _ (apTyped eg.1.1 xb).1).mp xb
  apply lawMono h (allNamed h.zf d.C) ((zf842 h.zf).fullField d.C) lr ar br
  intro i ia
  obtain ⟨w,wu,e⟩ := (aa _).mp ia
  exact (bb _).mpr ⟨w,sub' _ wu,e⟩

theorem jointMono (h : d.Inputs K) (ll : d.raw L) (lr : d.raw R)
    (sub' : sub U V) (u : Joint d p t L R U x) (v : Joint d p t L R V y) : le x y := by
  obtain ⟨f,ff,ef,vx⟩ := u
  obtain ⟨g,fg,eg,vy⟩ := v
  exact valueMono h ll ff fg vx vy (readsMono h lr sub' ⟨ff,ef⟩ ⟨fg,eg⟩)

theorem jointAdd (h : d.Inputs K) (c : Coordinates d P p t)
    (ll : d.raw L) (lr : d.raw R) (sl : Small d L) (sr : Small d R)
    (dis : ¬ ∃ w, E w U ∧ E w V) (un : spec W (fun i => E i U ∨ E i V))
    (u : Joint d p t L R U x) (v : Joint d p t L R V y) (w : Joint d p t L R W r) :
    d.plus x y r := by
  obtain ⟨f,ff,ef,vx⟩ := u
  obtain ⟨g,fg,eg,vy⟩ := v
  obtain ⟨s,fs,es,vr⟩ := w
  apply integralAdd h ll sl ff fg fs _ vx vy vr
  intro i a b e ia ib ie
  have xc := (apTyped ff.1 ia).1
  obtain ⟨A,aa,ar⟩ := (ef _ _ xc).mp ia
  obtain ⟨B,bb,br⟩ := (eg _ _ xc).mp ib
  obtain ⟨D,dd,dr⟩ := (es _ _ xc).mp ie
  refine ⟨?_,smallBelow h lr sr dr⟩
  obtain ⟨F,q,eq,fq,add⟩ := lr.2.2.1 _ _ _ _ ar br (by
    rintro ⟨j,ja,jb⟩
    obtain ⟨k,ku,ki,kj⟩ := (aa _).mp ja
    obtain ⟨l,lv,li,lj⟩ := (bb _).mp jb
    obtain rfl := c.unique _ _ _ _ ki kj li lj
    exact dis ⟨k,ku,lv⟩)
  have de : D = F := h.zf.ext _ _ (by
    intro j
    rw [dd,eq]
    change _ ↔ E j A ∨ E j B
    rw [aa,bb]
    constructor
    · rintro ⟨k,kw,z⟩
      exact ((un _).mp kw).elim (fun ku => .inl ⟨k,ku,z⟩) (fun kv => .inr ⟨k,kv,z⟩)
    · rintro (⟨k,ku,z⟩|⟨k,kv,z⟩)
      · exact ⟨k,(un _).mpr (.inl ku),z⟩
      · exact ⟨k,(un _).mpr (.inr kv),z⟩)
  subst F
  exact apUnique lr.1 fq dr ▸ add
end
end IU841.Link
