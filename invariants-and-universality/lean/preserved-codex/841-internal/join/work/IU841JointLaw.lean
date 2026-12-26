import IU841JointRise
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
variable {F : M}


theorem jointLaw (h : d.Inputs K) (c : Coordinates d P p t)
    (ll : d.raw L) (lr : d.raw R) (sl : Small d L) (sr : Small d R) :
    ∃ J, d.law (allY P) J ∧ ∀ U x, ap J U x ↔ sub U P ∧ Joint d p t L R U x := by
  have z := zf842 h.zf
  obtain ⟨D,ed⟩ := allNamed h.zf P
  obtain ⟨J,fj,ej⟩ := collect h.zf D d.num (Joint d p t L R) (jointBinary d p t L R)
    (by
      intro U _
      obtain ⟨x,u⟩ := jointExists h c ll lr U
      exact ⟨x,u,fun _ q => jointUnique h q u⟩)
    (fun _ _ _ q => by obtain ⟨_,_,_,v⟩ := q; exact v.1)
  have gj := fn842.mp ((fn842.mpr fj).dom (R := allY P) (fun i => (ed i).symm))
  have atJ (U x : M) : ap J U x ↔ sub U P ∧ Joint d p t L R U x :=
    (ej _ _).trans (and_congr (ed _) Iff.rfl)
  have readJ {U x : M} (ux : ap J U x) := ((atJ _ _).mp ux).2
  refine ⟨J,⟨gj,?_,?_,?_⟩,atJ⟩
  · obtain ⟨x,⟨nx,zx⟩,_⟩ := gj.2 d.z (fun _ e => (z.empty _ e).elim)
    have eq := jointAdd h c ll lr sl sr (fun ⟨_,e,_⟩ => z.empty _ e)
      (fun _ => ⟨fun e => .inl e,fun e => e.elim id id⟩) (readJ zx) (readJ zx) (readJ zx)
    exact plusCancel h eq (swapAdd h (plusZero h nx)) ▸ zx
  · intro U V x y ux vy dis
    obtain ⟨W,un⟩ := z.union U V
    have wp : sub W P := fun i iw => ((un _).mp iw).elim
      ((apTyped gj.1 ux).1 i) ((apTyped gj.1 vy).1 i)
    obtain ⟨r,⟨_,wr⟩,_⟩ := gj.2 _ wp
    exact ⟨W,r,un,wr,jointAdd h c ll lr sl sr dis un (readJ ux) (readJ vy) (readJ wr)⟩
  · intro F ff gr
    obtain ⟨W,wp,un⟩ := (z.fullField P).unions _ (fn842.mpr ff)
    obtain ⟨x,⟨nx,wx⟩,_⟩ := gj.2 _ wp
    refine ⟨W,x,(toUn ff).mp un,wx,nx,?_,?_⟩
    · rintro y ⟨i,U,iu,uy⟩
      exact jointMono h ll lr (fun _ e => (un _).mpr ⟨i,U,(apTyped ff.1 iu).1,iu,e⟩)
        (readJ uy) (readJ wx)
    · intro a na upper
      obtain ⟨g,fg,eg,vx⟩ := readJ wx
      obtain ⟨T,ft,ts⟩ := sectionSeries h c ll lr ff
      have seq := risingSections h c lr ff gr un ⟨fg,eg⟩ ft ts
      obtain ⟨b,fb⟩ := realize h nx
      obtain ⟨e,fe⟩ := realize h na
      have xb : matchCut d x b.val := (matchIff h).mpr ⟨nx,b.ok,fb⟩
      have ae : matchCut d a e.val := (matchIff h).mpr ⟨na,e.ok,fe⟩
      apply (valLe h fb fe).mpr
      apply integralLimit h ll sl seq vx xb
      intro i f tif
      obtain ⟨U,⟨up,iu⟩,_⟩ := ff.2 _ (apTyped ft.1 tif).1
      obtain ⟨y,⟨ny,uy⟩,_⟩ := gj.2 _ up
      obtain ⟨f',ff',ef',vy⟩ := readJ uy
      obtain rfl := (ts _ _ _ iu tif).unique h.zf ⟨ff',ef'⟩
      obtain ⟨r,fr⟩ := realize h ny
      have yr : matchCut d y r.val := (matchIff h).mpr ⟨ny,r.ok,fr⟩
      exact ⟨y,r,vy,yr,(matchOrder h yr ae).mp (upper _ ⟨i,U,iu,uy⟩)⟩

theorem jointCuts (h : d.Inputs K) (c : Coordinates d P p t)
    (ll : d.raw L) (lr : d.raw R) (sl : Small d L) (sr : Small d R) :
    ∃ m, IU842.law d.z d.w (allY P) m ∧ ∀ U x, sub U P → Joint d p t L R U x →
      matchCut d x (mass (zf842 h.zf) m U).val := by
  obtain ⟨J,lj,ej⟩ := jointLaw h c ll lr sl sr
  obtain ⟨m,cm⟩ := toCuts h (allNamed h.zf P) lj.1
  have lm := (cm.law h ((zf842 h.zf).fullField P)).mp lj
  exact ⟨m,lm,fun _ _ up u => cutMassAt h cm lm ((ej _ _).mpr ⟨up,u⟩)⟩
end
end IU841.Link
