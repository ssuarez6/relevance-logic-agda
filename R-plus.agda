module R-plus where

open import Data.String using (String)
open import Data.Nat using (ℕ; _≡ᵇ_)
open import Data.Bool using (Bool; false; true) renaming (_∨_ to _∨ᵇ_)
open import Data.Maybe using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

infixr 6 _⇒_
infixr 7 _∨_
infixr 8 _∧_

data Form : Set where
  Var : String → Form
  _⇒_ : Form → Form → Form
  _∨_ : Form → Form → Form
  _∧_ : Form → Form → Form

------------------------------------------------------
------------------- Subscript ------------------------
-- subscript represented by its characteristic function
Subscript : Set
Subscript = ℕ → Bool

-- empty subscript
∅ : Subscript
∅ = λ _ → false

-- singleton subscript
｛_｝ : ℕ → Subscript
｛ k ｝ = λ i → i ≡ᵇ k

-- subscript union
_⋃_ : Subscript → Subscript → Subscript
(α ⋃ β) i = α i ∨ᵇ β i

-- subscript equality
_≈_ : (σ τ : Subscript) → Set
σ ≈ τ = (i : ℕ) → σ i ≡ τ i

------------------------------------------------------
------------------- Context --------------------------
Ctx : Set
Ctx = ℕ → Maybe Form

-- empty context
∅Γ : Ctx
∅Γ = λ _ → nothing

-- extended context
-- Δ , k ∶ A means Δ extended with hypothesis A{k}
infixl 5 _,_∶_

_,_∶_ : Ctx → ℕ → Form → Ctx
(Δ , k ∶ A) i with i ≡ᵇ k
... | true  = just A
... | false = Δ i

-- subscripted formula
infix 4 _^_

record SubscriptedForm : Set where
  constructor _^_
  field
    formula   : Form
    subscript : Subscript

infix 3 _⊢_

data _⊢_ : Ctx → SubscriptedForm → Set where
  hyp : (Δ : Ctx) → (k : ℕ) → (A : Form) →
        Δ k ≡ just A → Δ ⊢ A ^ ｛ k ｝

  sub : (α β : Subscript) → (Δ : Ctx) → (A : Form) →
        α ≈ β → Δ ⊢ A ^ α → Δ ⊢ A ^ β

  -- let k be an empty tag. If assuming A with tag k, B is derived using exactly the hypotheses in α plus k,
  -- then without k (A ⇒ B) is entailed using just α
  ⇒I  : (Δ : Ctx) → (α : Subscript) → (A B : Form) → (k : ℕ) →
        Δ k ≡ nothing →
        α k ≡ false →
        Δ , k ∶ A ⊢ B ^ (α ⋃ ｛ k ｝ ) →
        Δ ⊢ (A ⇒ B) ^ α

  ⇒E  : (Δ : Ctx) → (α β : Subscript) → (A B : Form) →
        Δ ⊢ (A ⇒ B) ^ α → Δ ⊢ A ^ β → Δ ⊢ B ^ (α ⋃ β)

  ∧I  : (Δ : Ctx) → (α : Subscript) → (A B : Form) →
        Δ ⊢ A ^ α → Δ ⊢ B ^ α → Δ ⊢ (A ∧ B) ^ α

  ∧E₁ : (Δ : Ctx) → (α : Subscript) → (A B : Form) →
        Δ ⊢ (A ∧ B) ^ α → Δ ⊢ A ^ α

  ∧E₂ : (Δ : Ctx) → (α : Subscript) → (A B : Form) →
        Δ ⊢ (A ∧ B) ^ α → Δ ⊢ B ^ α

  ∨I₁ : (Δ : Ctx) → (α : Subscript) → (A B : Form) →
        Δ ⊢ A ^ α → Δ ⊢ (A ∨ B) ^ α

  ∨I₂ : (Δ : Ctx) → (α : Subscript) → (A B : Form) →
        Δ ⊢ B ^ α → Δ ⊢ (A ∨ B) ^ α  

  ∨E  : (Δ : Ctx) → (α β : Subscript) → (A B C : Form) → (h l : ℕ) →
        Δ h ≡ nothing → Δ l ≡ nothing →
        β h ≡ false → β l ≡ false →
        Δ ⊢ (A ∨ B) ^ α →
        Δ , h ∶ A ⊢ C ^ (β ⋃ ｛ h ｝) →
        Δ , l ∶ B ⊢ C ^ (β ⋃ ｛ l ｝) →
        Δ ⊢ C ^ (α ⋃ β)

  dist : (Δ : Ctx) → (α : Subscript) → (A B C : Form) →
         Δ ⊢ (A ∧ (B ∨ C)) ^ α →
         Δ ⊢ ((A ∧ B) ∨ C) ^ α

-- examples
p : Form
p = Var "p"

q : Form
q = Var "q"

-- ⇒I
id-p : ∅Γ ⊢ (p ⇒ p) ^ ∅
id-p = ⇒I ∅Γ ∅ p p 0 refl refl (hyp (∅Γ , 0 ∶ p) 0 p refl) 

-- ⇒E
Γ₁ : Ctx
Γ₁ = ∅Γ , 0 ∶ p , 1 ∶ (p ⇒ q)

mp-ex : Γ₁ ⊢ q ^ (｛ 1 ｝ ⋃ ｛ 0 ｝)
mp-ex = ⇒E Γ₁ ｛ 1 ｝ ｛ 0 ｝ p q
           (hyp Γ₁ 1 (p ⇒ q) refl)
           (hyp Γ₁ 0 p refl)

-- ∧I
Γ₀ : Ctx
Γ₀ = ∅Γ , 0 ∶ (p ∧ q)

conj-comm : ∅Γ ⊢ ((p ∧ q) ⇒ (q ∧ p)) ^ ∅
conj-comm =
  ⇒I ∅Γ ∅ (p ∧ q) (q ∧ p) 0 refl refl
    (∧I Γ₀ ｛ 0 ｝ q p
      (∧E₂ Γ₀ ｛ 0 ｝ p q (hyp Γ₀ 0 (p ∧ q) refl ))
      (∧E₁ Γ₀ ｛ 0 ｝ p q (hyp Γ₀ 0 (p ∧ q) refl )))
      
