import RR.ModelStatement
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Prescribed.Internal
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {o a c : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {P Q : N M → Prop}

def Meets (P : N M → Prop) (g : Real M) := ∃ w t, InCyl g w ∧ P (cp w t)
def Everywhere (P : N M → Prop) := ∀ w, ∃ x, InCyl x w ∧ Meets P x
def Prescribed (z g : Real M) :=
  ∀ P, Check (bit z) P → Everywhere P → Meets P g
def Generic (b g : Real M) :=
  ∀ P, Check (bit b) P → Meets P g ∨ ∃ w, InCyl g w ∧ ∀ x, InCyl x w → ¬ Meets P x

theorem eitherPC (a : Check o P) (b : Check o Q) : Check o (fun i => P i ∨ Q i) :=
  (a.neg.both b.neg).neg.congr fun _ => by simp [or_iff_not_imp_left]

theorem selfPC (h : TLe g x) (d : Computes (bit x) a) :
    Check (bit x) (fun i => InCyl g (a i)) :=
  checkEvery (T:=fun i j => bit g j = bool (look (a i) j))
    (Check.eq (Computes.ap h ident.right) ((d.ap ident.left).look ident.right).bool) d.left

def Compatible (P : N M → Prop) (w : N M) := ∃ x, InCyl x w ∧ Meets P x

theorem compatible_iff (P : N M → Prop) (w : N M) :
    Compatible P w ↔ ∃ z, InCyl (sample (lo z)) w ∧ InCyl (sample (lo z)) (lo (hi z))
      ∧ P (cp (lo (hi z)) (hi (hi z))) := by
  constructor
  · rintro ⟨x,a,u,t,c,h⟩
    let m := plus (lo w) (lo u)
    have g := agreeCyl (a:=x) (n:=m) (sample_mem _)
    refine ⟨cp (Cyl x m) (cp u t),?_⟩
    simp only [lo_cp,hi_cp]
    exact ⟨a.transfer (g.mono (leP _ _)),c.transfer (g.mono (leQ _ _)),h⟩
  rintro ⟨z,a,c,h⟩
  exact ⟨_,a,_,_,c,h⟩

theorem compatiblePC (a : Check (bit b) P) : Check (bit (jump b)) (Compatible P) := by
  apply Check.congr _ (fun i => (compatible_iff P i).symm)
  apply jump_query
  exact (inCylPC ident.right.left ident.left).both
    ((inCylPC ident.right.left ident.right.right.left).both
      (a.pre (ident.right.right.left.pair ident.right.right.right)))

theorem prescribed_generic (l : TLe b y) (h : Prescribed (jump y) g) : Generic b g := by
  intro P p
  let Q := fun i => P i ∨ ¬ Compatible P (lo i)
  have pc : Check (bit (jump y)) Q :=
    Computes.trans (jump_mono l) (eitherPC (Computes.trans (le_jump b) p)
      ((compatiblePC p).pre ident.left).neg)
  have d : Everywhere Q := by
    intro w
    by_cases e : Compatible P w
    · obtain ⟨x,r,u,t,k,r'⟩ := e
      exact ⟨x,r,u,t,k,.inl r'⟩
    exact ⟨_,sample_mem w,w,0,sample_mem w,.inr (by rw [lo_cp];exact e)⟩
  obtain ⟨w,t,z,q⟩ := h Q pc d
  rcases q with u|u
  · exact .inl ⟨w,t,z,u⟩
  rw [lo_cp] at u
  exact .inr ⟨w,z,fun x l p => u ⟨x,l,p⟩⟩

/-- A uniform family of open descriptions, with index i. -/
def instanceAt (P : N M → Prop) (i z : N M) := P (cp i z)

theorem instancePC (p : Check o P) (i : N M) : Check o (instanceAt P i) :=
  p.pre ((kon i).pair ident)

theorem possiblePC (p : Check (bit b) P) :
    Check (bit (jump b)) (fun i => Compatible (instanceAt P (lo i)) (hi i)) := by
  apply Check.congr _ (fun i => (compatible_iff _ _).symm)
  apply jump_query
  exact (inCylPC ident.right.left ident.left.right).both
    ((inCylPC ident.right.left ident.right.right.left).both
      (p.pre (ident.left.left.pair (ident.right.right.left.pair ident.right.right.right))))

def decided (P : N M → Prop) (g : Real M) (i z : N M) :=
  InCyl g (lo z) ∧ (instanceAt P i (cp (lo z) (hi z)) ∨ ¬ Compatible (instanceAt P i) (lo z))

theorem decidePC (p : Check (bit b) P) :
    Check (bit (join (jump b) g)) (fun i => decided P g (lo i) (hi i)) := by
  have r := join_l (jump b) g
  have u : Check (bit (join (jump b) g)) P := Computes.trans ((le_jump b).trans r) p
  have v := (possiblePC p).pre (ident.left.pair ident.right.left)
  have v' := Check.congr v (Q:=fun i => Compatible (instanceAt P (lo i)) (lo (hi i)))
    (fun i => by simp only [lo_cp,hi_cp])
  exact (selfPC (join_r _ _) ident.right.left).both (eitherPC
    (u.pre (ident.left.pair (ident.right.left.pair ident.right.right)))
    (Computes.trans r v'.neg))

theorem decision (p : Check (bit b) P) (h : Generic b g) :
    Check (bit (join (jump b) g)) (fun i => Meets (instanceAt P i) g) := by
  let d := fun i => minim (decided P g i)
  have f := decidePC (g:=g) p
  have spec (i : N M) : IU823FO.Machine.Smallest (decided P g i) (d i) := by
    apply min_spec
    · have u := f.pre ((kon i).pair ident)
      intro Γ A I t; exact (u.congr (Q:=decided P g i) (fun _ => by simp only [lo_cp,hi_cp])).localPred t
    rcases h _ (instancePC p i) with ⟨w,t,a,z⟩|⟨w,a,z⟩
    · exact ⟨cp w t,by simp only [decided,lo_cp,hi_cp]; exact ⟨a,.inl z⟩⟩
    refine ⟨cp w 0,?_⟩
    simp only [decided,lo_cp,hi_cp]
    exact ⟨a,.inr fun ⟨x,e,k⟩ => z x e k⟩
  have v : Computes (bit (join (jump b) g)) d := by
    apply Computes.search f
    intro i
    simp only [lo_cp,hi_cp,zero_test]
    exact ⟨(spec i).1,fun j l t => (spec i).2 j l (zero_test.mp t)⟩
  have u : Check (bit (join (jump b) g)) P :=
    Computes.trans ((le_jump b).trans (join_l _ _)) p
  apply (u.pre (ident.pair (v.left.pair v.right))).congr
  intro i
  have r := (spec i).1
  exact ⟨fun q => ⟨_,_,r.1,q⟩,fun q => r.2.resolve_right (fun e => e ⟨_,r.1,q⟩)⟩

end FirstJump.Prescribed.Internal
