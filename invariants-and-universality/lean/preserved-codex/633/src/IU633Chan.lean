import IU633Count
open IU16410 IU823FO Classical
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}} {K Q : M.obj}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

def first (M : Model.{u}) (K : M.obj) (f : M.obj → M.obj) (d : M.obj) :=
  pick M.empty fun a => M.mem a K ∧ f a = d ∧
    ∀ b, M.mem b K → f b = d → a = b ∨ M.mem a b

theorem first_spec {f : M.obj → M.obj} (hk : (model M).ordinal K)
    (v : V (base M) f) {d : M.obj} (hd : M.mem d (img M K f)) :
    let a := first M K f d
    M.mem a K ∧ f a = d ∧ ∀ b, M.mem b K → f b = d → a = b ∨ M.mem a b := by
  obtain ⟨x,hx,e⟩ := (img_mem K v _).mp hd
  obtain ⟨X,h⟩ := sep (M:=M) K (v.eq (V.const d))
  obtain ⟨a,ha,min⟩ := hk.2 X (fun b hb => ((h b).mp hb).1)
    ⟨x,(h x).mpr ⟨hx,e.symm⟩⟩
  have t := (h _).mp ha
  let P := fun a => M.mem a K ∧ f a = d ∧
    ∀ b, M.mem b K → f b = d → a = b ∨ M.mem a b
  have u : P a := ⟨t.1,t.2,fun b hb he => min b ((h _).mpr ⟨hb,he⟩)⟩
  have uniq (b) (hb : P b) : b = a := by
    rcases hb.2.2 a t.1 t.2 with e'|l
    · exact e'
    rcases u.2.2 b hb.1 hb.2.1 with e'|k
    · exact e'.symm
    · exact ((model M).asym _ _ k l).elim
  change P (pick M.empty P)
  rwa [pick_spec u uniq]

theorem firstDef {Γ : Type u} {A : Ctx M Γ} {y : Γ → M.obj}
    (K : M.obj) {f : M.obj → M.obj} (v : V (base M) f) (d : V A y) :
    V A (fun a => first M K f (y a)) := by
  unfold first
  apply V.pick (V.const _)
  apply D.and; · fo
  apply D.and
  · exact (atLast v _).eq d.up
  apply D.all; apply D.imp; · fo
  apply D.imp
  · exact (atLast v _).eq d.up.up
  fo

def reals (M : Model.{u}) := M.power M.omega
def codes (M : Model.{u}) := img M (reals M) fun x => code (view M x)
theorem codes_spec (M : Model.{u}) (x : M.obj) :
    M.mem x (codes M) ↔ ∃ r : Real M, x = code r := by
  rw [codes,img_mem _ (codeDef (RV.view (V.root _)))]
  constructor
  · rintro ⟨_,_,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨r,rfl⟩
    exact ⟨r.v,(M.power_spec _ _).mpr r.sub,by rw [view_eq]⟩

/-- AD consequences proved by PerfectGame.perfectSet and noCoverAD, stated for internal sets and internal graphs. -/
def Perfect (M : Model.{u}) := ∀ U, M.sub U (codes M) →
  ¬ (model M).count M.omega U → into M (reals M) U
def NoCover (M : Model.{u}) := ∀ K, (model M).ordinal K → ∀ R,
  M.sub R (cart M K (reals M)) →
  (∀ a, M.mem a K → (model M).count M.omega (cutSet M (reals M)
    (fun x => M.mem (M.ordered a x) R))) →
  ¬ ∀ x, M.mem x (reals M) → ∃ a, M.mem a K ∧ M.mem (M.ordered a x) R

theorem chan (ps : Perfect M) (nc : NoCover M) (hk : (model M).ordinal K)
    (hq : QuotSet M Q) {f : M.obj → M.obj} (v : V (base M) f)
    (maps : ∀ a, M.mem a K → M.mem (f a) Q) :
    (model M).count M.omega (img M K f) := by
  let D := img M K f
  let U := M.sUnion D
  have df (d) (hd : M.mem d D) : ∃ x : Real M, d = cls x := by
    obtain ⟨a,ha,rfl⟩ := (img_mem K v _).mp hd
    exact (hq _).mp (maps a ha)
  have sub : M.sub U (codes M) := by
    intro x hx
    obtain ⟨d,hd,hx⟩ := (M.union_spec _ _).mp hx
    obtain ⟨r,rfl⟩ := df d hd
    obtain ⟨s,rfl,_⟩ := (class_spec _ _).mp hx
    exact (codes_spec M _).mpr ⟨s,rfl⟩
  have cu : (model M).count M.omega U := by
    apply Classical.byContradiction
    intro n
    obtain ⟨g,eg⟩ := ps U sub n
    let J := reals M
    let P (z) := ∃ a x, z = M.ordered a x ∧ M.mem (read M g x) (f a)
    have pd : IU823FO.D (base M) P := by
      unfold P
      apply IU823FO.D.ex; apply IU823FO.D.ex; apply IU823FO.D.and; · fo
      exact ((V.const _).rd (V.last _)).mem (atLast v _).up
    obtain ⟨R,hR⟩ := sep (cart M K J) pd
    have test {a x} (ha : M.mem a K) (hx : M.mem x J) :
        M.mem (M.ordered a x) R ↔ M.mem (read M g x) (f a) := by
      rw [hR]
      constructor
      · rintro ⟨_,b,y,e,h⟩
        obtain ⟨rfl,rfl⟩ := op_inj (M:=M) e
        exact h
      · exact fun h => ⟨(cart_spec (M:=M) _ _ _).mpr ⟨a,x,rfl,ha,hx⟩,a,x,rfl,h⟩
    apply nc K hk R (fun _ h => ((hR _).mp h).1)
    · intro a ha
      obtain ⟨r,hr⟩ := (hq _).mp (maps a ha)
      obtain ⟨j,ej⟩ := count_class r
      let X := cutSet M J (fun x => M.mem (M.ordered a x) R)
      have mem {x} (hx : M.mem x X) : M.mem x J ∧ M.mem (read M g x) (cls r) := by
        have u := (cut_mem (M:=M) J (p:=fun x => M.mem (M.ordered a x) R) (by fo) x).mp hx
        exact ⟨u.1,hr ▸ (test ha u.1).mp u.2⟩
      obtain ⟨t,ht,_⟩ := formEmb (M:=M) (X:=X) (Y:=M.omega)
        ((V.const j).rd ((V.const g).rd (V.root M)))
        (fun _ hx => (read_mem (M:=M) ej.1 (mem hx).2).1) (by
          intro x y hx hy e
          have h := (read_mem (M:=M) ej.1 (mem hx).2).2
          rw [e] at h
          have k := ej.2 _ _ _ h (read_mem (M:=M) ej.1 (mem hy).2).2
          have t := (read_mem (M:=M) eg.1 (mem hx).1).2
          rw [k] at t
          exact eg.2 _ _ _ t (read_mem (M:=M) eg.1 (mem hy).1).2)
      exact ⟨t,ht⟩
    · intro x hx
      obtain ⟨d,hd,l⟩ := (M.union_spec _ _).mp (read_mem (M:=M) eg.1 hx).1
      obtain ⟨ha,he,_⟩ := first_spec hk v hd
      exact ⟨_,ha,(test ha hx).mpr (by rw [he]; exact l)⟩
  have w : V (base M) (fun z => cls (unpack M z)) :=
    clsDef (FnV.tape (FnV.rd (V.root M)))
  have eq : D = img M U (fun z => cls (unpack M z)) := by
    apply M.ext
    intro d
    rw [img_mem U w]
    constructor
    · intro hd
      obtain ⟨r,rfl⟩ := df d hd
      exact ⟨code r,(M.union_spec _ _).mpr ⟨_,hd,(class_spec r _).mpr ⟨r,rfl,eRefl r⟩⟩,
        by rw [unpack_code]⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨d,hd,l⟩ := (M.union_spec _ _).mp hx
      obtain ⟨r,rfl⟩ := df d hd
      obtain ⟨s,rfl,e⟩ := (class_spec _ _).mp l
      rw [unpack_code,← (cls_eq _ _).mpr e]
      exact hd
  change (model M).count M.omega D
  rw [eq]
  exact count_image w cu

end IU633FO
